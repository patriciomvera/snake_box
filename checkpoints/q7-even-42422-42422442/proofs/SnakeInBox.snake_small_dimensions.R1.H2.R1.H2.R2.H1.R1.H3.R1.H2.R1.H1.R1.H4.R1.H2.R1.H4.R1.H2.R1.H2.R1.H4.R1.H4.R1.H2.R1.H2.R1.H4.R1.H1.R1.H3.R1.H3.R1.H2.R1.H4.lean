import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s35299 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473729) (lf 101165136740374) (lf 90119)) (node (lf 99517816152213) (lf 1144052856904466556) (lf 99517816152213) (lf 99517816152213)) (node (lf 186924762071108) (lf 9298059832039456702516) (lf 186924762071108) (lf 186924762071108)) (node (lf 17114718383) (lf 1044942873944719428) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 3482023) (lf 8707908129171172032550) (lf 10134659219)) (node (lf 1564861) (lf 9371846796239801221150) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 8855355995265201438784) (lf 2056415) (lf 2056415)) (node (lf 113038991888536552793096246) (lf 140754334679156) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1368227) (lf 864783491928686632) (lf 1071984262045827152) (lf 1368227)) (node (lf 17248559293) (lf 9298122875837170237480) (lf 17248559293) (lf 17248559293)) (node (lf 7047258181) (lf 9298276029010826690656) (lf 7047258181) (lf 7047258181)) (node (lf 68727329366077) (lf 140751984590856) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1417261) (lf 1008911876090257472) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 7084360467899201519662) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052578913616040) (lf 129752775164012) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3547567) (lf 1108015258624950286) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3391821) (lf 9003074039953478221846) (lf 1335443)) (node (lf 65424633258023) (lf 7527046288075924013086) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 9298239976024551850036) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248952559) (lf 1130522267014070342) (lf 17248952559) (lf 17248952559))) (node (node (lf 3691241495) (lf 3219847) (lf 17181376592) (lf 3691241495)) (node (lf 1548349) (lf 9150666011339979096094) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 9298276011418640646208) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363734) (lf 107762072190984) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 6641602578041397330052) (lf 900827139401121836) (lf 9076861061328427384936) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 9297942734051098345516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 12349300744) (lf 16443547813) (lf 16443547813)) (node (lf 2089087) (lf 747687700647411724) (lf 2089087) (lf 2089087))) (node (node (lf 61026049810471) (lf 963880284506996808) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 7379562416274619760686) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1044925283906158628) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473689) (lf 1071946881200668708) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1153029267752779812) (lf 1543577607)) (node (lf 135801968418967) (lf 9297942726354516951070) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401673) (lf 9298059833138968330294) (lf 5973401673) (lf 5973401673)) (node (lf 68727329415221) (lf 138005084799056) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 963870385950048390) (lf 774706001822973982) (lf 140753864425588) (lf 963870385950048390)) (node (lf 1135012671898681516) (lf 7379508369780556333096) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 193520556818512) (lf 9372026963314640552008) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775554777) (lf 140748494503944) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8486322024707362447522) (lf 1008901984982138926) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503794375) (lf 8265006130714777223212) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 138004682096648) (lf 15638257863) (lf 15638257863)) (node (lf 9408965512754617893054) (lf 127550328799244) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1433769) (lf 1008918477656555596) (lf 1433769) (lf 1433769)) (node (lf 1062970472097464516) (lf 9298077843139431333934) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091565) (lf 1044926383417786406) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227941) (lf 134152767832180) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 1153051257985663012) (lf 4899282953)) (node (lf 136901614280873) (lf 9297978755151535980574) (lf 136901614280873) (lf 136901614280873)) (node (lf 136354476007638) (lf 9371954895824997842998) (lf 136354476007638) (lf 136354476007638)) (node (lf 9298276040563618513076) (lf 1062977065811017832) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1302559) (lf 1008895937332641822) (lf 9076861041537218084932) (lf 1302559)) (node (lf 12819292319) (lf 9298023796645367906344) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 9298276018015710412876) (lf 1990885) (lf 1990885)) (node (lf 136904835801273) (lf 107757508788232) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15637749925) (lf 864791194952532022) (lf 15637749925) (lf 15637749925)) (node (lf 48933166964745) (lf 8265105209906579554348) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205487820840) (lf 137999849668622) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304224555201) (lf 972859988789870606) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7717969971) (lf 1080987066810892384) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192777) (lf 7084369478396991160372) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291503) (lf 129754721378412) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359023) (lf 1062968269248233560) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 140749837615126) (lf 1106053)) (node (lf 101716973625493) (lf 7084306415907579953182) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 9150503893848021368884) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856946257) (lf 1098986069473263684) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 3211639) (lf 1153052357631524902) (lf 14161207443)) (node (lf 2056381) (lf 9150503881753393463326) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 8265105220901695832128) (lf 1728667) (lf 1728667)) (node (lf 140204444672231) (lf 12348129288) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 29140078370853) (lf 963862690173468712) (lf 140753998102608) (lf 29140078370853)) (node (lf 2105537) (lf 9298167911833444024360) (lf 2105537) (lf 2105537)) (node (lf 7315693605) (lf 9372081028500401651824) (lf 7315693605) (lf 7315693605)) (node (lf 1711436586065690684) (lf 1108015258624950280) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 11068532857727317475340) (lf 1116998271643877440) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118760746303684) (lf 8855247898978539700270) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726091) (lf 972859991139221526) (lf 15906726091) (lf 15906726091)) (node (lf 3227913) (lf 101165137297430) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3178833) (lf 747687703466000420) (lf 872488965)) (node (lf 11437260579116744491030) (lf 9150359766565317345310) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8191327264458147414166) (lf 7527136373262611120182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248952553) (lf 1098987168984891462) (lf 17248952553) (lf 17248952553))) (node (node (lf 30238650327059) (lf 3441021) (lf 1098997068683182168) (lf 30238650327059)) (node (lf 8389140541) (lf 9372062969021915398174) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 8265060189303468556360) (lf 1843423) (lf 1843423)) (node (lf 9372063017957162926262) (lf 127553281785864) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 9076897092324469669996) (lf 8412526040113556504708)) (node (lf 1026932878649893058) (lf 8264952087519248678956) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449944167) (lf 108862053597192) (lf 7449944167) (lf 7449944167)) (node (lf 14093884496544902529086) (lf 101166210138124) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11142328850567594852366) (lf 1080973869248479299) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 8855301942174068244526) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630956) (lf 1071946881670430756) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440925) (lf 972868788909965350) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 1044925280483409956) (lf 2617368583)) (node (lf 9076653869361651925158) (lf 7379508364282998194206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794713) (lf 8855355989767643299894) (lf 794713) (lf 794713)) (node (lf 8389566565) (lf 1044953871208480856) (lf 8389566565) (lf 8389566565))) (node (node (lf 18790662152) (lf 819744752982736926) (lf 8560181070686570725444) (lf 18790662152)) (node (lf 4362592287) (lf 7379517376979811090472) (lf 4362592287) (lf 4362592287)) (node (lf 15101305049) (lf 8265105227498765598796) (lf 15101305049) (lf 15101305049)) (node (lf 141303956299961) (lf 1044926379994693640) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1384489) (lf 1135002774548742190) (lf 1384489) (lf 1384489)) (node (lf 14430036103) (lf 9371810775139363586092) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 138005219033096) (lf 16040911015) (lf 16040911015)) (node (lf 141304359002305) (lf 1071975465952673804) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12953428137) (lf 1117004868713644108) (lf 12953428137) (lf 12953428137)) (node (lf 1062970472097464516) (lf 9298122879135705120814) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127393965) (lf 1071947981182058534) (lf 139104127393965) (lf 139104127393965)) (node (lf 3211559) (lf 107762072289348) (lf 3211559) (lf 3211559)))) (node (node (node (lf 5167489035) (lf 3228009) (lf 1044936279760633894) (lf 5167489035)) (node (lf 1116994424628740264) (lf 7896071241543333707806) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 778323) (lf 9298276005921082507318) (lf 778323) (lf 778323)) (node (lf 1135043461982748852) (lf 140753058881640) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12819095703) (lf 1116979577060089886) (lf 140750776565830) (lf 12819095703)) (node (lf 17114325151) (lf 8265042157312772997160) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 9150593984532266614870) (lf 1990887) (lf 1990887)) (node (lf 9187586568371679461560) (lf 108857020432392) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1400875) (lf 1008913531129298998) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 9371909854331165917228) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 17180876814) (lf 136904835915977) (lf 136904835915977)) (node (lf 9482770506747171569856) (lf 140748494503950) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 16308936883) (lf 1117015865977405536) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078755400) (lf 9297978767246163886132) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194347) (lf 138005085356148) (lf 16175194347) (lf 16175194347)) (node (lf 3522869) (lf 1071984264596013160) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 8560181045397803286550) (lf 1597573)) (node (lf 6936804533563976614036) (lf 8264898036627138740254) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 8855401024664405458996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657386792662171728) (lf 140750642962500) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12080816274) (lf 3342711) (lf 972885284000301124) (lf 12080816274)) (node (lf 2056383) (lf 8855401012569777553438) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 9371909865326282195008) (lf 15101305037) (lf 15101305037)) (node (lf 136905775440055) (lf 17179967496) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88255274414891845003001860) (lf 1134999476013858856) (lf 8781713147352444665944) (lf 88255274414891845003001860)) (node (lf 680003) (lf 9372062974519473537064) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 10401988616) (lf 15906709733) (lf 15906709733)) (node (lf 141304224653501) (lf 129749619949580) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15906218155) (lf 1144019866924613667) (lf 15906218155) (lf 15906218155)) (node (lf 127557845983428) (lf 7084369475098456277038) (lf 127557845983428) (lf 127557845983428)) (node (lf 1941613) (lf 140754333909014) (lf 1941613) (lf 1941613)) (node (lf 3326221) (lf 972859992816943126) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 882806693040783396) (lf 4630618117)) (node (lf 11437512784544503480342) (lf 6715398556030482104350) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798001593970114710) (lf 9150449851752004452406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 140754334302278) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 3359103) (lf 1071984267011932264) (lf 118209782145171)) (node (lf 499757) (lf 7527046293573482151976) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 8265105225299742343240) (lf 14967038111) (lf 14967038111)) (node (lf 66528440393817) (lf 101165136265224) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 88858040197222780681601030) (lf 1135001675037114412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878448541828) (lf 7896026213243641315372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986864231) (lf 16844980232) (lf 7986864231) (lf 7986864231)) (node (lf 141304358953199) (lf 12348686348) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 16040452263) (lf 1135017068199903304) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 7527172397661583638574) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 140748495478820) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359007) (lf 140748629639206) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 1107975676206120996) (lf 4765048839)) (node (lf 9076653868811560468630) (lf 8855247890182446678046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 8265105215404137693238) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028083) (lf 1071975468972752984) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 18791202824) (lf 878307491057238046) (lf 1098986069003206724) (lf 18791202824)) (node (lf 8523341879) (lf 9150404808059149271080) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 9371909871923351961676) (lf 843877) (lf 843877)) (node (lf 141303956283625) (lf 12348686344) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 57727112224777) (lf 1144021519413788718) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 8855337969871575646252) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 16845832204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358904033) (lf 1108015258624950284) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1974445) (lf 1144026468625399884) (lf 1974445) (lf 1974445)) (node (lf 14899822790) (lf 9298167915131978907694) (lf 14899822790) (lf 14899822790)) (node (lf 9298240007368015970476) (lf 140748629696550) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3326247) (lf 108861583917126) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9887797121270128132100) (lf 3359083) (lf 1153029267886997542) (lf 9887797121270128132100)) (node (lf 499763) (lf 9298023791147809767454) (lf 499763) (lf 499763)) (node (lf 1558312547588390986) (lf 7896107289032050409536) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 69827109511255) (lf 1130537662727225452) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1843359) (lf 1135014319085289502) (lf 1153040265150922822) (lf 1843359)) (node (lf 175926223028284) (lf 7896125290236420390952) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925315) (lf 9298239994716249522262) (lf 1925315) (lf 1925315)) (node (lf 1024123) (lf 140750776483848) (lf 1024123) (lf 1024123))) (node (node (lf 3154468875) (lf 900827140743299136) (lf 3154468875) (lf 3154468875)) (node (lf 57730333810761) (lf 9371954890327439704108) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803273) (lf 12349300884) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162371) (lf 107757508788238) (lf 3162371) (lf 3162371))) (node (node (lf 8929043885775664726162) (lf 1144037459110920259) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 8265006135112823734324) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 891820488761327684) (lf 140203907735727) (lf 140203907735727)) (node (lf 3359035) (lf 140753327259756) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 8560262110191096102934) (lf 1597575)) (node (lf 9002857884217955877012) (lf 6420241643651337650206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 8855446060660679245876) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363565) (lf 108859906195526) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1237015) (lf 3449251) (lf 118759604551760) (lf 1237015)) (node (lf 1400987) (lf 8855446048566051340318) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 9371954901322555981888) (lf 1826911) (lf 1826911)) (node (lf 140204310323415) (lf 127550328258568) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99517413499013) (lf 810742501865848876) (lf 9076870059731589120088) (lf 99517413499013)) (node (lf 1728707) (lf 7895990184446622285868) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 90170355646472) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513900345131196) (lf 118757188632588) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15906349229) (lf 918844280247222339) (lf 15906349229) (lf 15906349229)) (node (lf 15772262603) (lf 8855256906177794457646) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 138001058660388) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293455) (lf 747687708029403172) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 1062950678135930916) (lf 13221798021)) (node (lf 101717107859607) (lf 7895990176750040891422) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 7896107283534492270646) (lf 8120901719) (lf 8120901719)) (node (lf 16309182643) (lf 138004279394384) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145159) (lf 3473791) (lf 1071986466035187820) (lf 118209782145159)) (node (lf 16980123837) (lf 9297933724652820332584) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 9150593976835685220424) (lf 1843297) (lf 1843297)) (node (lf 1693419988264484952) (lf 101166075904008) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 100617059377319) (lf 878307492130979886) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027664485213765386246) (lf 9371765739143089799212) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 138004279394312) (lf 7986798631) (lf 7986798631)) (node (lf 9445881521099734106334) (lf 17181376524) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12953444525) (lf 1144024269602144328) (lf 12953444525) (lf 12953444525)) (node (lf 12249124496039062568972) (lf 7896125293534955274286) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104396091621) (lf 1130511269750145062) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490079) (lf 118759605043288) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2751537159) (lf 3514795) (lf 1153040262869221412) (lf 2751537159)) (node (lf 136902151184567) (lf 7084369466302363254814) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930391) (lf 9371909859828724056118) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104933028021) (lf 1130538760896692312) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 2326540) (lf 918821190502998046) (lf 8707836088069808390212) (lf 2326540)) (node (lf 12953575607) (lf 7896071247040891846696) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 9371954907919625748556) (lf 843843) (lf 843843)) (node (lf 136905641107641) (lf 134152767569928) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416524455) (lf 963869287243235380) (lf 12416524455) (lf 12416524455)) (node (lf 48933703852103) (lf 8265060173910305767468) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642281) (lf 16844980236) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304224751841) (lf 118757188632590) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1080969475363537064) (lf 1117010368419266646) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 130856783528134) (lf 9372026949020989390894) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856929839) (lf 16845832272) (lf 62129856929839) (lf 62129856929839)) (node (lf 3391789) (lf 129752305074256) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1215988393071165446) (lf 3342703) (lf 140748629082150) (lf 1215988393071165446)) (node (lf 516139) (lf 8265042151815214858270) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 9298059838636526469184) (lf 2056413) (lf 2056413)) (node (lf 69826975260727) (lf 140754334613612) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 319523) (lf 774711505823563816) (lf 1062968266563715152) (lf 319523)) (node (lf 21475369020) (lf 9371864816135868874792) (lf 21475369020) (lf 21475369020)) (node (lf 8929278100447367282850) (lf 9372081014206750490710) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089211) (lf 17180524552) (lf 2089211) (lf 2089211))) (node (node (lf 15772000427) (lf 963875884313002048) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877828) (lf 9298276000423524368428) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579048063144) (lf 118757658886232) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293443) (lf 1044953867785797646) (lf 3293443) (lf 3293443))) (node (node (lf 1387172460931489842) (lf 1144046259834699888) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1531287650886631492) (lf 9371810779537410097204) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 16040943791) (lf 138001863278660) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 8707601875600417259542) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548871) (lf 3506497) (lf 972878684648833046) (lf 548871)) (node (lf 134702322573477) (lf 6346436652957855711262) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 7896125296833490157620) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017710) (lf 1130531062973005892) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013707411) (lf 3195253) (lf 1153049059096592422) (lf 12013707411)) (node (lf 1548467) (lf 7896125284738862252062) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 9150503900445091135552) (lf 1826971) (lf 1826971)) (node (lf 140204444672243) (lf 140754334695542) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1400995) (lf 900812295390167080) (lf 140753058463824) (lf 1400995)) (node (lf 1581241) (lf 9371909852132142661672) (lf 1581241) (lf 1581241)) (node (lf 7047258149) (lf 9372063005305799114848) (lf 7047258149) (lf 7047258149)) (node (lf 1711436586065756268) (lf 1062977062656868360) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 59926403915789) (lf 1008913531800387648) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 7527082325669036064814) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 130852286791790) (lf 7449976939) (lf 7449976939)) (node (lf 3383707) (lf 140753326931982) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3457357) (lf 9076861016248450646038) (lf 1597587)) (node (lf 65424633258007) (lf 7895981169550786134046) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976533143) (lf 9298276004821570879540) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419347177) (lf 1044943973456347206) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5838725143) (lf 3375485) (lf 1044953873154637912) (lf 5838725143)) (node (lf 4362575925) (lf 9298239963929923944478) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 9372062987713613070400) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968363702) (lf 108861583835144) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8412526040113757855906) (lf 918828892922937388) (lf 1153051262549065832) (lf 8412526040113757855906)) (node (lf 125907840344261) (lf 9371729710346070769708) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 16845832200) (lf 15369543845) (lf 15369543845)) (node (lf 69826975227999) (lf 90165322481676) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 61026049777679) (lf 1008916274136809507) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 7527136368864564609070) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792429645) (lf 1130531060825522212) (lf 68726792429645) (lf 68726792429645)) (node (lf 3522841) (lf 140748495421476) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 891802891542118436) (lf 2617319431)) (node (lf 105015642742935) (lf 9371729702649489375262) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901719) (lf 9371846809433940754486) (lf 8120901719) (lf 8120901719)) (node (lf 8389599349) (lf 138005219033168) (lf 8389599349) (lf 8389599349))) (node (node (lf 963870386419851398) (lf 878297595452440606) (lf 140753998643318) (lf 963870386419851398)) (node (lf 1564735) (lf 7527082322370501181480) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 9298276015816687157320) (lf 193520556769360) (lf 193520556769360)) (node (lf 136905775554745) (lf 101166210138120) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8486285992611741450374) (lf 1008901980485607470) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512007) (lf 8855301941074556616748) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 134150821412872) (lf 15638257831) (lf 15638257831)) (node (lf 141304359002361) (lf 17180524556) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1581231) (lf 1008918473160097859) (lf 1581231) (lf 1581231)) (node (lf 120960038027460) (lf 9371864819434403758126) (lf 120960038027460) (lf 120960038027460)) (node (lf 139104127590605) (lf 1130531060959739942) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260709) (lf 135252279459958) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152082650513412) (lf 3342691) (lf 1153052357497307172) (lf 9740205152082650513412)) (node (lf 136902151184553) (lf 9371765731446508404766) (lf 136902151184553) (lf 136902151184553)) (node (lf 136354006221000) (lf 9150666024534118629430) (lf 136354006221000) (lf 136354006221000)) (node (lf 1135043461982863540) (lf 1130533264412213352) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1288063580368977934) (lf 1008893184392585246) (lf 1153051260133146692) (lf 1288063580368977934)) (node (lf 17114325175) (lf 9371810772940340330536) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 9372062994310682837068) (lf 1876163) (lf 1876163)) (node (lf 9445854497302812360920) (lf 972885277557686280) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 128105521160357) (lf 963870386754863158) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 8855401020266358947884) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 16845832206) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141303956250849) (lf 747687700647411726) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 92487031301390908245950482) (lf 1080987063388209219) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513262256791060552) (lf 7527091336166825705524) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13503521126143666995246) (lf 138004548485228) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3457327) (lf 1071975468502990936) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 7969876227838769135638) (lf 1138821)) (node (lf 134702591025317) (lf 7379454321087469649950) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 9298077846437966217268) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856913489) (lf 1130537660042870852) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 1153055656166457382) (lf 7748434236364146507923)) (node (lf 1564851) (lf 9298077834343338311710) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 8855401031261475225664) (lf 2056395) (lf 2056395)) (node (lf 140204444672215) (lf 5368807432) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 55528357437477) (lf 1008898686447255592) (lf 8707908156658962727000) (lf 55528357437477)) (node (lf 565315) (lf 9371954888128416448552) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9372081032898448162936) (lf 7852564549) (lf 7852564549)) (node (lf 141304224719085) (lf 140753326931976) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11068532865973856059404) (lf 1116998268757762112) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 127556839325892) (lf 9150395804158429397038) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943819) (lf 1062934734277804054) (lf 16040943819) (lf 16040943819)) (node (lf 3293449) (lf 882788000269369366) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 7969741127546529169444) (lf 2483101701)) (node (lf 11437512784544503578662) (lf 9297933719155262193694) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061571222) (lf 7896071254737473241142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153054011731837160) (lf 1107994368239648838) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 47832447049751) (lf 3473789) (lf 1108004267937939544) (lf 47832447049751)) (node (lf 4094074925) (lf 9372080983420424912926) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 8855355999663247949896) (lf 17114603743) (lf 17114603743)) (node (lf 9372058511608756486326) (lf 129752305074184) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368103) (lf 1080958479508570156) (lf 1153055660864077932) (lf 1368103)) (node (lf 918844288368394372) (lf 9297969755648862617644) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986815079) (lf 108859906113544) (lf 7986815079) (lf 7986815079)) (node (lf 14093884496544902398014) (lf 1062940778772611084) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745452199) (lf 1080973874818842696) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162629) (lf 9150449847353957941294) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1130534359360454692) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473693) (lf 1044926382948024358) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764852231) (lf 3539291) (lf 1062939679261327396) (lf 4764852231)) (node (lf 9076653869361651925142) (lf 7527082316872943042590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901705) (lf 9150503894947532996662) (lf 8120901705) (lf 8120901705)) (node (lf 68727329300533) (lf 1044953869060997208) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 153937533648904) (lf 819741998096760862) (lf 1153030369411907652) (lf 153937533648904)) (node (lf 8523358271) (lf 7527091329569755938856) (lf 8523358271) (lf 8523358271)) (node (lf 17248821469) (lf 8855401037858544992332) (lf 17248821469) (lf 17248821469)) (node (lf 136905775456473) (lf 1062940778772611080) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 22542605918217) (lf 1135002771931029550) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777927) (lf 7527172396562072010796) (lf 15503777927) (lf 15503777927)) (node (lf 16577781959) (lf 17181138952) (lf 16577781959) (lf 16577781959)) (node (lf 141304358969585) (lf 140751984590860) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1417385) (lf 1117004870861127756) (lf 1417385) (lf 1417385)) (node (lf 129757137707204) (lf 9371909855430677545006) (lf 129757137707204) (lf 129757137707204)) (node (lf 9298240007368016167116) (lf 1130534359494672422) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3227943) (lf 1044942875622441028) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42334217674763) (lf 3260777) (lf 1062950678270148646) (lf 42334217674763)) (node (lf 1116998273120780456) (lf 8265006123018195828766) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778315) (lf 9372062982216054931510) (lf 778315) (lf 778315)) (node (lf 2023543) (lf 140754334580840) (lf 2023543) (lf 2023543))) (node (node (lf 14966579351) (lf 1116999920575774750) (lf 8560262136579375169606) (lf 14966579351)) (node (lf 9371810785588483047582) (lf 9150485872852442087464) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892547) (lf 9298167937122211463254) (lf 1892547) (lf 1892547)) (node (lf 9445854497302006923448) (lf 972886377069330440) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3154485291) (lf 900825483422728227) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 8855446056262632734764) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803301) (lf 17181925390) (lf 136905372803301) (lf 136905372803301)) (node (lf 9482770506746634698944) (lf 1044926379994693646) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 12282388627) (lf 1135030259721961539) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 7379562419573154644020) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 138005219573878) (lf 140203907735783) (lf 140203907735783)) (node (lf 3359031) (lf 140753058824296) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 972859988790345750) (lf 1138823)) (node (lf 9002857885867424759972) (lf 8855193846986918133790) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511405016791359471638) (lf 9150548929844295155764) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1657386792662138960) (lf 140750642700356) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 98966046916740) (lf 3375481) (lf 1062957276547874884) (lf 98966046916740)) (node (lf 1466539) (lf 9150548917749667250206) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 8855446067257749012544) (lf 16980386013) (lf 16980386013)) (node (lf 136905775308983) (lf 90162369511432) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88255274414894044026257412) (lf 1144006675268616232) (lf 9076861052532334362712) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 6715398563727063498796) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 16844439560) (lf 16443580645) (lf 16443580645)) (node (lf 139104664527069) (lf 82473304375308) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 130303739125925) (lf 1144019869408149568) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 7527091332868290822190) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 747687708499165220) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162383) (lf 1044917586855002134) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 101166076264484) (lf 4630814725)) (node (lf 101717107957927) (lf 7084333437505344225310) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 9298023804341949300790) (lf 1777753) (lf 1777753)) (node (lf 16443662547) (lf 118757658394704) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 3383707) (lf 1099005864776204392) (lf 100615985488007)) (node (lf 8389107757) (lf 8264916056523206393896) (lf 8389107757) (lf 8389107757)) (node (lf 2089183) (lf 9150548940839411433544) (lf 2089183) (lf 2089183)) (node (lf 66528440295513) (lf 972859988789870600) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88859811084653856798556166) (lf 1144008874291871788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 8264961094718503436332) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 118757658394632) (lf 7449927751) (lf 7449927751)) (node (lf 141304358953151) (lf 118759604551692) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 16040583343) (lf 1135017065582231619) (lf 16040583343) (lf 16040583343)) (node (lf 12249124497688531386436) (lf 8265042160611307880494) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139104127639757) (lf 140754334023716) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408159) (lf 107764488765508) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 140748494864420) (lf 11208417415)) (node (lf 106115288719541) (lf 9150395795362336374814) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120967257) (lf 8855401025763917086774) (lf 8120967257) (lf 8120967257)) (node (lf 136905641320629) (lf 1071975466825269336) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1302683) (lf 900809546275553310) (lf 1107993268392165444) (lf 1302683)) (node (lf 4228243487) (lf 9297978760649094119464) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 8855446073854818779212) (lf 942181) (lf 942181)) (node (lf 141303956283577) (lf 118759604551688) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1333122667058085896) (lf 864790095440904244) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 48933166964805) (lf 9298059827641410191404) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 107762541953036) (lf 1908841) (lf 1908841)) (node (lf 141304358904001) (lf 140753326931980) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1581225) (lf 1008923970718318659) (lf 1581225) (lf 1581225)) (node (lf 15973564614) (lf 9371954891426951331886) (lf 15973564614) (lf 15973564614)) (node (lf 9298226494919463764140) (lf 140754334040102) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3424553) (lf 972886381096009798) (lf 3424553) (lf 3424553)))) (node (node (node (lf 25840603750411) (lf 3195245) (lf 972868784883367974) (lf 25840603750411)) (node (lf 499755) (lf 9371810767442782191646) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 8265042170506912530496) (lf 1827037) (lf 1827037)) (node (lf 69827109511223) (lf 1108015261108060268) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1843393) (lf 1144003926154002462) (lf 1153049061244076102) (lf 1843393)) (node (lf 175926223028284) (lf 8265060171711282511912) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925283) (lf 9372026971011221946454) (lf 1925283) (lf 1925283)) (node (lf 1040507) (lf 118753162035208) (lf 1040507) (lf 1040507))) (node (node (lf 7181033515) (lf 918839888039215168) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852041) (lf 9150666019036560490540) (lf 48933703852041) (lf 48933703852041)) (node (lf 136905372803241) (lf 16845832340) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195139) (lf 140750642249742) (lf 3195139) (lf 3195139))) (node (node (lf 1482805) (lf 1144037463741677664) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 8855301945472603127860) (lf 16309182611) (lf 16309182611)) (node (lf 16175194287) (lf 891820486613844036) (lf 16175194287) (lf 16175194287)) (node (lf 3391803) (lf 140753864130676) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3408201) (lf 8707836062781040951318) (lf 1204363)) (node (lf 9002857885867424645268) (lf 6641602572536254922782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 9150593965840568942644) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194349) (lf 138001997496390) (lf 16175194349) (lf 16175194349))) (node (node (lf 2080563219) (lf 3473785) (lf 127555697705040) (lf 2080563219)) (node (lf 2056363) (lf 9150593953745941037086) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 9150666030031676768320) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323383) (lf 17179983880) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125906229502117) (lf 819749694678155308) (lf 1153052360986968152) (lf 125906229502117)) (node (lf 1613893) (lf 8264925065921484406828) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 137999715434504) (lf 15906676933) (lf 15906676933)) (node (lf 9445872513900345000124) (lf 127553281785868) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1062952877763674276) (lf 918844288233209928) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 9150404811357684154414) (lf 13758980235) (lf 13758980235)) (node (lf 62129722662957) (lf 1130512369127571492) (lf 62129722662957) (lf 62129722662957)) (node (lf 3375385) (lf 101166076821540) (lf 3375385) (lf 3375385)))) (node (node (node (lf 107763146588293) (lf 3408215) (lf 1098979475154960420) (lf 107763146588293)) (node (lf 135802102669479) (lf 8264925058224903012382) (lf 135802102669479) (lf 135802102669479)) (node (lf 729175) (lf 8265042165009354391606) (lf 729175) (lf 729175)) (node (lf 9224480056519836713138) (lf 129752774836304) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 819742003734659206) (lf 3506559) (lf 1108015263054217324) (lf 819742003734659206)) (node (lf 12685058221) (lf 7084333443002902364200) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 9298167929425630068808) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1693419988130267224) (lf 90165322481672) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 127005875314855) (lf 900827139535339566) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736542807803314182) (lf 7379562415175108132908) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 129752774836232) (lf 6912794663) (lf 6912794663)) (node (lf 9445881521099734106302) (lf 972885277557686284) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1433773) (lf 963882476215304259) (lf 1433773) (lf 1433773)) (node (lf 12249124497688531337228) (lf 8265060175009817395246) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507057823949) (lf 1130512369261789222) (lf 132507057823949) (lf 132507057823949)) (node (lf 3522847) (lf 127555698065512) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4899020807) (lf 3539297) (lf 8707908128071660404772) (lf 4899020807)) (node (lf 136901614297257) (lf 7379517371482252951582) (lf 136901614297257) (lf 136901614297257)) (node (lf 136903762043081) (lf 8855446061760190873654) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641205941) (lf 140751985139800) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2326588) (lf 918841536971112478) (lf 8781623064364780814404) (lf 2326588)) (node (lf 12953575583) (lf 8265006128515753967656) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 9150666036628746534988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956185305) (lf 135252279214088) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15637749927) (lf 1008905279020490804) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874311) (lf 9150503889449974857772) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 129752774836236) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304224751809) (lf 127553281785870) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1466419) (lf 1135024762163740739) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 9298276001523035996206) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856897071) (lf 138003206307928) (lf 62129856897071) (lf 62129856897071)) (node (lf 3457325) (lf 130851816718416) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1215997189164187654) (lf 3375473) (lf 8560262118987189125158) (lf 1215997189164187654)) (node (lf 1007679) (lf 8855337962174994251806) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 9371846814931498893376) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 1130537662861443182) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 352291) (lf 783718705078321192) (lf 1071975465952673872) (lf 352291)) (node (lf 1581247) (lf 8265105207707556298792) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 9150666047623862812768) (lf 1876069) (lf 1876069)) (node (lf 2056435) (lf 1044953867785797640) (lf 2056435) (lf 2056435))) (node (node (lf 11745452171) (lf 963875879145463872) (lf 11745452171) (lf 11745452171)) (node (lf 99135164195684672269221896) (lf 9372062976718496792620) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8855486620552901755048) (lf 118757188919384) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3449251) (lf 1071975465952673806) (lf 3449251) (lf 3449251))) (node (node (lf 1387172460931489828) (lf 1135043453861691459) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 186922882973764) (lf 7896107282434980642868) (lf 186922882973764) (lf 186922882973764)) (node (lf 17114718439) (lf 972885282054144068) (lf 17114718439) (lf 17114718439)) (node (lf 3375425) (lf 828753600967917590) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155659) (lf 3522881) (lf 1044936278686892054) (lf 155659)) (node (lf 103916265447589) (lf 6420223629252828135454) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 8265060178308352278580) (lf 65426915254343) (lf 65426915254343)) (node (lf 1974385) (lf 1062957274601717828) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 3277173) (lf 9076861025044543668262) (lf 14161191059)) (node (lf 1548459) (lf 8265060166213724373022) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 9298077853035035983936) (lf 1728715) (lf 1728715)) (node (lf 136905775538391) (lf 9932210184) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1466531) (lf 900812289283219496) (lf 1108015258624950352) (lf 1466531)) (node (lf 17248559289) (lf 8855446054063609479208) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 9372081019704308629600) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050675347516) (lf 1071984262045827080) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11068316684945203691532) (lf 1080969474624847936) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906181) (lf 7896017207143898185774) (lf 128107668906181) (lf 128107668906181)) (node (lf 109412288176133265261412394) (lf 17181925524) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3178761) (lf 738672812193251350) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 1153051257046138902) (lf 7158066364012550996100)) (node (lf 65425170161703) (lf 8264916051025648255006) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116066455) (lf 9372080995515052818484) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175177961) (lf 1062958374113345606) (lf 16175177961) (lf 16175177961))) (node (node (lf 3691175943) (lf 3391869) (lf 1062968271664152664) (lf 3691175943)) (node (lf 4362575917) (lf 9372026940224896368670) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 9372081002112122585152) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968232630) (lf 9932767240) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8412490009117514285188) (lf 1008900885470511148) (lf 1153052362060709992) (lf 8412490009117514285188)) (node (lf 112713432342661) (lf 7084360466799689891884) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 107762541953032) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 69826975227967) (lf 1044925280483049484) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11142112669538808283150) (lf 1008916280780783688) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388921869) (lf 7896071250339426730030) (lf 44535388921869) (lf 44535388921869)) (node (lf 68726792429613) (lf 1062939682415673380) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375389) (lf 101166211039270) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 1153030367264423972) (lf 4764803079)) (node (lf 135801968320663) (lf 6715425577628246376478) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 7896125297933001785398) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867061) (lf 17181139024) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7896026205551422750854) (lf 810737553727979550) (lf 891820483728162884) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 8264952085320225423400) (lf 4362592311) (lf 4362592311)) (node (lf 15101321433) (lf 9372062992111659581512) (lf 15101321433) (lf 15101321433)) (node (lf 141303956300009) (lf 91264834125832) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8486322021408760414342) (lf 1008913530592428078) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 9150449846254446313516) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 138005084798984) (lf 16577847527) (lf 16577847527)) (node (lf 141304359002353) (lf 1044953867785797644) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 16174817455) (lf 1008918479804039244) (lf 16174817455) (lf 16174817455)) (node (lf 129756131049668) (lf 8855401021365870575662) (lf 129756131049668) (lf 129756131049668)) (node (lf 139104127590573) (lf 1062940781927301158) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309861) (lf 17181376660) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006739467) (lf 3178857) (lf 882806693175001126) (lf 1006739467)) (node (lf 864792845495992488) (lf 7379562407478526738462) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1117015867454570696) (lf 9298239977124063477814) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1117027414004498612) (lf 1130534363923857512) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1288081174635470870) (lf 1008913529518686238) (lf 972886377069412422) (lf 1288081174635470870)) (node (lf 12819226783) (lf 7527172394363048755240) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 9372081008709192351820) (lf 1876131) (lf 1876131)) (node (lf 9445854497302812360888) (lf 1044942872669356040) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15637881001) (lf 963877534855512118) (lf 15637881001) (lf 15637881001)) (node (lf 48933703852101) (lf 9150548925446248644652) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807751456828358694338600) (lf 138004279394318) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141303956119745) (lf 90165322481678) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 12282405043) (lf 1080987068958376032) (lf 12282405043) (lf 12282405043)) (node (lf 1513271052884082760) (lf 7896026217641687826484) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 13503584176538450182190) (lf 130854233006190) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3195187) (lf 140751985082456) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 8707745990788493377558) (lf 1204357)) (node (lf 134702591025301) (lf 7527028273677414498334) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 9371864822732938641460) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129722695761) (lf 1107993268728021060) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 98966046916740) (lf 3277175) (lf 1153056755678101542) (lf 98966046916740)) (node (lf 1564843) (lf 9371864810638310735902) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 9150548936441364922432) (lf 1663131) (lf 1663131)) (node (lf 140204444672183) (lf 118753161478152) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 55528894341157) (lf 1008913530189774888) (lf 8781695132953935151192) (lf 55528894341157)) (node (lf 581699) (lf 9298239969427482083368) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 10401972232) (lf 7852564517) (lf 7852564517)) (node (lf 141304224719069) (lf 140753461166088) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11068532865973856010252) (lf 1135012670153392192) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044953874296258756) (lf 9297969756748374245422) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943787) (lf 1130533258909286422) (lf 16040943787) (lf 16040943787)) (node (lf 3326217) (lf 891795199524126742) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 8707610890496253411364) (lf 4630585349)) (node (lf 11437512784544503578646) (lf 9371720695450234617886) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076770979996205891734) (lf 8265006136212335362102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913395) (lf 140750777180230) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 3506557) (lf 140751985377368) (lf 100615985488019)) (node (lf 499765) (lf 6420241649148895789096) (lf 499765) (lf 499765)) (node (lf 1827031) (lf 9298077857433082495048) (lf 1827031) (lf 1827031)) (node (lf 2039929) (lf 130851816718344) (lf 2039929) (lf 2039929))) (node (node (lf 30239724216359) (lf 1116987276527599660) (lf 1153056760375722092) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 9371756731943835041836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 138001997414408) (lf 7047274567) (lf 7047274567)) (node (lf 14093884496544365527102) (lf 140748628738060) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 16040452267) (lf 1117002666804314179) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 9298023799943902789678) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091627) (lf 1130537657895387172) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490077) (lf 1062940781457539110) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3318163) (lf 1071946878650286116) (lf 2617434119)) (node (lf 9076626847213796245654) (lf 7896017198347805163550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729161) (lf 9298077847537477845046) (lf 729161) (lf 729161)) (node (lf 8389566517) (lf 1130531064315183192) (lf 8389566517) (lf 8389566517))) (node (node (lf 18791202838) (lf 864780749256523806) (lf 972885277557784644) (lf 18791202838)) (node (lf 4228309039) (lf 7896026211044618059816) (lf 4228309039) (lf 4228309039)) (node (lf 17248821465) (lf 9150548943038434689100) (lf 17248821465) (lf 17248821465)) (node (lf 136905775456441) (lf 140748628738056) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57727112241189) (lf 1144009971319816227) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 7896107278036934131756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 17181925384) (lf 16577781927) (lf 16577781927)) (node (lf 141304358969569) (lf 140753058463756) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 16174653609) (lf 1135019267223158860) (lf 16174653609) (lf 16174653609)) (node (lf 16040681671) (lf 8855446057362144362542) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368016167084) (lf 1130537658029604902) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3260711) (lf 1071964473386713156) (lf 3260711) (lf 3260711)))) (node (node (node (lf 5167489029) (lf 3309929) (lf 1098979475289178150) (lf 5167489029)) (node (lf 1116998273120764072) (lf 8855301933377975222302) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1007711) (lf 9372080996614564446262) (lf 1007711) (lf 1007711)) (node (lf 66528440377431) (lf 1071986464089030764) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 999903581552459926) (lf 1134996726899245086) (lf 8707836089169320017990) (lf 999903581552459926)) (node (lf 1581121) (lf 9298059825442386935848) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 9371954913417183887446) (lf 1892515) (lf 1892515)) (node (lf 9445854496202495295672) (lf 1044943972181000200) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3020251147) (lf 900825489529700416) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 9150593961442522431532) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835899593) (lf 85222218694678) (lf 136904835899593) (lf 136904835899593)) (node (lf 9482770504547611443392) (lf 140748628738062) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 16308953267) (lf 1135030264486920288) (lf 16308953267) (lf 16308953267)) (node (lf 712787) (lf 7527136372163099492404) (lf 712787) (lf 712787)) (node (lf 16175194343) (lf 17181376667) (lf 16175194343) (lf 16175194343)) (node (lf 3408183) (lf 1071986463619268716) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1062931982679932950) (lf 1204359)) (node (lf 9002857885867424759956) (lf 9150341752166807830558) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215052822) (lf 9298122882434240004148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1657386792527921232) (lf 140754334285892) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 98966046916740) (lf 3408249) (lf 140750643200068) (lf 98966046916740)) (node (lf 1466523) (lf 9298122870339612098590) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 9150593972437638709312) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421719) (lf 91262015356936) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99517413531813) (lf 783720896249823267) (lf 1153051261475323992) (lf 99517413531813)) (node (lf 1630403) (lf 7084333445201925619756) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 10403086344) (lf 15638241477) (lf 15638241477)) (node (lf 139104664527037) (lf 91269397528588) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12684992677) (lf 1144019866924638272) (lf 12684992677) (lf 12684992677)) (node (lf 7181279307) (lf 7896026214343152943150) (lf 7181279307) (lf 7181279307)) (node (lf 62129722712109) (lf 1130494776941264932) (lf 62129722712109) (lf 62129722712109)) (node (lf 3211535) (lf 1062931985364516886) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 972878685588357156) (lf 11074183301)) (node (lf 101717107957911) (lf 7379481342685233922078) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 9371810780636921724982) (lf 6510288983) (lf 6510288983)) (node (lf 16577880275) (lf 118755510911056) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532423) (lf 3408255) (lf 1108013064030961768) (lf 118208171532423)) (node (lf 1024061) (lf 8855211866882985787432) (lf 1024061) (lf 1024061)) (node (lf 1826975) (lf 9298122893429356281928) (lf 1826975) (lf 1826975)) (node (lf 66528306077785) (lf 1062931982679457800) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 88859811120682653817520134) (lf 810743601377476654) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 8855256905078282829868) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927719) (lf 138003205521416) (lf 7449927719) (lf 7449927719)) (node (lf 141304358887615) (lf 127555697704972) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1071961176664260774) (lf 1135017070347386952) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12248998395249496195084) (lf 8855337970971087274030) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139104127639725) (lf 101166211096614) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440927) (lf 108864000393286) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 8560262117887677497380) (lf 13355901063)) (node (lf 101717107974313) (lf 9297969747952281223198) (lf 101717107974313) (lf 101717107974313)) (node (lf 8120901705) (lf 9150548930943806783542) (lf 8120901705) (lf 8120901705)) (node (lf 139104664576181) (lf 1098997064589541464) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269907) (lf 900806791725080606) (lf 140750642348100) (lf 1269907)) (node (lf 8523341871) (lf 7379562412976084877352) (lf 8523341871) (lf 8523341871)) (node (lf 827459) (lf 9150593979034708475980) (lf 827459) (lf 827459)) (node (lf 136905641238745) (lf 127555697704968) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1333122667058069512) (lf 864790088998453300) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57729259987013) (lf 9371846803936382615596) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 138001863180300) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304358772929) (lf 90169885884430) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1974441) (lf 1008923977362178134) (lf 1974441) (lf 1974441)) (node (lf 15973728458) (lf 9150666020136072118318) (lf 15973728458) (lf 15973728458)) (node (lf 9298240007367613317292) (lf 138001864130628) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3457321) (lf 118757188632656) (lf 3457321) (lf 3457321)))) (node (node (node (lf 25840603750407) (lf 3244397) (lf 1044926379995037734) (lf 25840603750407)) (node (lf 1007677) (lf 7527172388865490616350) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 8855337980866691924032) (lf 1810643) (lf 1810643)) (node (lf 66528440279095) (lf 1130538762238869612) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 15033958558) (lf 1144001175226966046) (lf 9076861042636729712710) (lf 15033958558)) (node (lf 175926223028284) (lf 9150503887250951602216) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 9298276023513268551766) (lf 1990851) (lf 1990851)) (node (lf 1007723) (lf 127550328799240) (lf 1007723) (lf 1007723))) (node (node (lf 11745468587) (lf 918839882200670272) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 9298239971626505338924) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 10403086416) (lf 136904835670185) (lf 136904835670185)) (node (lf 3219847) (lf 118753162035214) (lf 3219847) (lf 3219847))) (node (node (lf 64324987412517) (lf 1117024662070427760) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771729391762) (lf 9150449850652492824628) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17114718443) (lf 1130512371275055172) (lf 17114718443) (lf 17114718443)) (node (lf 3473723) (lf 828752501456273430) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 1153040261929697302) (lf 1335435)) (node (lf 1499191) (lf 7084324430306089467934) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 9298167918430513791028) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419363561) (lf 972886381565771846) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3691175955) (lf 3539321) (lf 129754720993360) (lf 3691175955)) (node (lf 2056347) (lf 9298167906335885885470) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 9298239982621621616704) (lf 8523620447) (lf 8523620447)) (node (lf 140204310192311) (lf 91269397528584) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125905692565637) (lf 864785697394393132) (lf 1153055659521900632) (lf 125905692565637)) (node (lf 5167980613) (lf 8855220876281263800364) (lf 5167980613) (lf 5167980613)) (node (lf 15906676901) (lf 91269867290632) (lf 15906676901) (lf 15906676901)) (node (lf 9445872513899808129212) (lf 130851816718348) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1433647) (lf 963880277192015907) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 9297978763947629002798) (lf 1925323) (lf 1925323)) (node (lf 68727060930637) (lf 90170356006948) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408153) (lf 90169886244900) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3424599) (lf 140749837729828) (lf 1105927)) (node (lf 135802102669463) (lf 8855220868584682405918) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 8855337975369133785142) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 138004547862608) (lf 2007157) (lf 2007157))) (node (node (lf 963857191810515078) (lf 3539327) (lf 140753327554668) (lf 963857191810515078)) (node (lf 16980091061) (lf 8264925063722461151272) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457315920) (lf 9371954905720602493000) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303956300021) (lf 972867685371379720) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 127005875364007) (lf 918829992434565166) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 7527136367765052981292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 138004547862536) (lf 16040927463) (lf 16040927463)) (node (lf 9445881521099733975230) (lf 140750642249740) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 16174669997) (lf 963882483530252364) (lf 16174669997) (lf 16174669997)) (node (lf 130305886871749) (lf 8855355985369596788782) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 137999850012710) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178789) (lf 129754721321068) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2751537157) (lf 3195235) (lf 1153049058962374692) (lf 2751537157)) (node (lf 106115288703145) (lf 7527091324072197799966) (lf 106115288703145) (lf 106115288703145)) (node (lf 136904298930377) (lf 9150593966940080570422) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664461493) (lf 140751984877656) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 19059408908) (lf 963859941058854942) (lf 1153040265016705092) (lf 19059408908)) (node (lf 17114341567) (lf 8855301938875533361192) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 9298239989218691383372) (lf 1892581) (lf 1892581)) (node (lf 141303956185273) (lf 17181376520) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 128105521160359) (lf 1008913530995081268) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453641) (lf 9298077842039919706156) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 138004547862540) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304224686305) (lf 129752305074190) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3691421747) (lf 1144031961552699459) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 9372062977818008420398) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 127555698122856) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506477) (lf 17181081680) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1215997190170861578) (lf 3408241) (lf 8781623047872106397734) (lf 1215997190170861578)) (node (lf 417835) (lf 9150485867354883948574) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 7896125303430559924288) (lf 1827027) (lf 1827027)) (node (lf 113039213253971786519593046) (lf 140754334629998) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 417827) (lf 819747502097350696) (lf 140751984590928) (lf 417827)) (node (lf 17248559295) (lf 8855401018067335692328) (lf 17248559295) (lf 17248559295)) (node (lf 7315726437) (lf 9298240000213807661152) (lf 7315726437) (lf 7315726437)) (node (lf 2056427) (lf 1062968266563715080) (lf 2056427) (lf 2056427))) (node (node (lf 15772016811) (lf 1008911876090232867) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485861384) (lf 9372080991117006307372) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150634525732254580904) (lf 138003206013016) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3482023) (lf 140751984590862) (lf 3482023) (lf 3482023))) (node (node (lf 101716973740197) (lf 1144050653250650179) (lf 101716973740197) (lf 101716973740197)) (node (lf 186924762071122) (lf 8265042163909842763828) (lf 186924762071122) (lf 186924762071122)) (node (lf 140203773452463) (lf 972885279906660420) (lf 140203773452463) (lf 140203773452463)) (node (lf 3408193) (lf 7969741119849947774998) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 1062950677196406806) (lf 77978150488493595035746308)) (node (lf 103916265447573) (lf 6715371534432717832222) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 8855355988668131672116) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946281) (lf 1130533261996294212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 3162487) (lf 1153051258119880742) (lf 12013723795)) (node (lf 1548443) (lf 8855355976573503766558) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 9371864829330008408128) (lf 2056403) (lf 2056403)) (node (lf 136905775538359) (lf 90162369495048) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1351717) (lf 918826693899681832) (lf 140753326932048) (lf 1351717)) (node (lf 17248559289) (lf 9150593959243499175976) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 9298276037806919712880) (lf 7315693637) (lf 7315693637)) (node (lf 1711436586065756220) (lf 140753058463752) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11068532865973856059428) (lf 1080969471201927232) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044953874296258756) (lf 8264952088618760306734) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 138001058545686) (lf 16040960235) (lf 16040960235)) (node (lf 3211529) (lf 747680011448008726) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3539277) (lf 828753601907441700) (lf 1089541)) (node (lf 65424633159703) (lf 8855211861385427648542) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 7379562420672666271798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248952557) (lf 1071965571220619334) (lf 17248952557) (lf 17248952557))) (node (node (lf 5838921751) (lf 3416479) (lf 1071975470918910040) (lf 5838921751)) (node (lf 532541) (lf 9298275992726942973982) (lf 532541) (lf 532541)) (node (lf 15101321431) (lf 7896125307828606435400) (lf 15101321431) (lf 15101321431)) (node (lf 9150697582724241866934) (lf 118757188632584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8412526037914533249156) (lf 1008900880973979692) (lf 9076870070726705397868) (lf 8412526037914533249156)) (node (lf 125907571875973) (lf 7896017206044386557996) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 138001863180296) (lf 1892455) (lf 1892455)) (node (lf 14093884496544902529118) (lf 140748494503948) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11142328850567594852390) (lf 1080973872671359048) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551710789) (lf 8265006131814288850990) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 1130533259848810532) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391773) (lf 91269397872678) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 972867685371740196) (lf 1543626759)) (node (lf 7010591510958326464662) (lf 7084360459103108497438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 8265060179407863906358) (lf 8120967257) (lf 8120967257)) (node (lf 8121131061) (lf 17181925456) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972877321) (lf 810734798842003486) (lf 7969885260326791331908) (lf 5972877321)) (node (lf 4362592303) (lf 7084369471799921393704) (lf 4362592303) (lf 4362592303)) (node (lf 17248821471) (lf 9372081006510169096264) (lf 17248821471) (lf 17248821471)) (node (lf 141303956299993) (lf 972868784883023880) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 8486322024707295297670) (lf 1116988376039227438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 9298023798844391161900) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 135250333057032) (lf 16040911047) (lf 16040911047)) (node (lf 141304359002337) (lf 1062968266563715084) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1974447) (lf 1080976071694614604) (lf 1974447) (lf 1974447)) (node (lf 129757137707210) (lf 9150548926545760272430) (lf 129757137707210) (lf 129757137707210)) (node (lf 130307497500845) (lf 1130533259983028262) (lf 130307497500845) (lf 130307497500845)) (node (lf 3162407) (lf 891820488291565636) (lf 3162407) (lf 3162407)))) (node (node (node (lf 111062084173963) (lf 3211625) (lf 972878685722574886) (lf 111062084173963)) (node (lf 1116998273120780468) (lf 7527136360068471586846) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136354476007624) (lf 9372026953419035902006) (lf 136354476007624) (lf 136354476007624)) (node (lf 1135041812513980596) (lf 1130538761970434152) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1288081174635470862) (lf 1080950779504255006) (lf 1044943972181082182) (lf 1288081174635470862)) (node (lf 17114325167) (lf 7896107275837910876200) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 8855446079352376918102) (lf 1925351) (lf 1925351)) (node (lf 9445854497302812229816) (lf 140750642249736) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1044936279962468516) (lf 1008906378532118582) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874309) (lf 9298122878036193493036) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 129752774836238) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482770506747171700928) (lf 1044925280483049486) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 12148170899) (lf 1117015860944044099) (lf 12148170899) (lf 12148170899)) (node (lf 1513271053890756684) (lf 8264961099116549947444) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 140203907735787) (lf 138004682702958) (lf 140203907735787) (lf 140203907735787)) (node (lf 3424565) (lf 1062977065341255784) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 7969885235038023893014) (lf 1335429)) (node (lf 134702322458773) (lf 7895963155152276619294) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 8265105214304626065460) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1657386792662171752) (lf 1130538759554515012) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10000416900) (lf 3309943) (lf 107764488208452) (lf 10000416900)) (node (lf 1564827) (lf 8265105202209998159902) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 9298122889031309770816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775440087) (lf 127550328242184) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88255274378863047984037892) (lf 1080956280485314600) (lf 1153049062452035672) (lf 88255274378863047984037892)) (node (lf 614467) (lf 9298275998224501112872) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 16844423176) (lf 6778560549) (lf 6778560549)) (node (lf 141304224653533) (lf 9932226572) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11611234469) (lf 1135012667535679552) (lf 11611234469) (lf 11611234469)) (node (lf 127557845983430) (lf 9371756733043346669614) (lf 127557845983430) (lf 127557845983430)) (node (lf 9224444023324234301610) (lf 1071941933532561430) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244301) (lf 82473304850454) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 1153012775078117412) (lf 2483134469)) (node (lf 11437512780695877238806) (lf 6641611579735509680158) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061472918) (lf 8855301946572114755638) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986896947) (lf 140750776918086) (lf 7986896947) (lf 7986896947))) (node (node (lf 118208171532435) (lf 3539325) (lf 1062977067757174888) (lf 118208171532435)) (node (lf 8389107765) (lf 7084324435803647606824) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 9371864833728054919240) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393833) (lf 17181081608) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 56628540203047) (lf 1116999921515298860) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026930679425286276) (lf 7084369473998944649260) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 10402529288) (lf 7047274535) (lf 7047274535)) (node (lf 115457101795695841518534718) (lf 107764488110092) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12819226791) (lf 1117002671837872200) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162573) (lf 9371810776238875213870) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 1130538757407031332) (lf 132507057873101) (lf 132507057873101)) (node (lf 3522845) (lf 1071947980712296486) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 1098968476817162276) (lf 4764917767)) (node (lf 9076653869361651826838) (lf 8264952079822667284510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991321) (lf 9371864823832450269238) (lf 991321) (lf 991321)) (node (lf 112434676557187077582389300) (lf 1062968269717995608) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 153937533648904) (lf 864777994370547742) (lf 1044942872669454404) (lf 153937533648904)) (node (lf 4228309023) (lf 8855256902879259574312) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942040) (lf 9298122895628379537484) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 136905775325369) (lf 107764488110088) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 57727112241161) (lf 1144009973803499566) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 8265042159511796252716) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 137999849668620) (lf 15503777959) (lf 15503777959)) (node (lf 141304358969537) (lf 1071986461069115404) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1581229) (lf 1144026466477916236) (lf 1581229) (lf 1581229)) (node (lf 130856783528134) (lf 9150593962542034059310) (lf 130856783528134) (lf 130856783528134)) (node (lf 8855504637150434525356) (lf 1130538757541249062) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3309863) (lf 140750642905156) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5167751181) (lf 3342697) (lf 140749837746214) (lf 5167751181)) (node (lf 516157) (lf 9150449838557864919070) (lf 516157) (lf 516157)) (node (lf 680011) (lf 7527172407557188288576) (lf 680011) (lf 680011)) (node (lf 66528440377399) (lf 1130534364192292972) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1581215) (lf 1134993975838007326) (lf 8781623065464292442182) (lf 1581215)) (node (lf 175926223028284) (lf 9371846801737359360040) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990891) (lf 9150666042126304673878) (lf 1990891) (lf 1990891)) (node (lf 2056315) (lf 1062958370958917640) (lf 2056315) (lf 2056315))) (node (node (lf 7181017131) (lf 900825483422752832) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 9298167914032467279916) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 91269868191782) (lf 136904835899561) (lf 136904835899561)) (node (lf 9482761497348356702400) (lf 17181376526) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 16308920467) (lf 1144037459110920227) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 7896071253637961613364) (lf 16309215443) (lf 16309215443)) (node (lf 17114734831) (lf 17181925560) (lf 17114734831) (lf 17114734831)) (node (lf 3424567) (lf 1108015260638298220) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 140747555340310) (lf 1335431)) (node (lf 9002839869819446395028) (lf 9297915704756752678942) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 9371909858729212428340) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 108862053679174) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12080816260) (lf 3424633) (lf 140750777417798) (lf 12080816260)) (node (lf 2056371) (lf 9371909846634584522782) (lf 2056371) (lf 2056371)) (node (lf 138553499295948) (lf 9298167925027583557696) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204310421687) (lf 118753161494536) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125906229469349) (lf 783720904101576748) (lf 9003083083436616695896) (lf 125906229469349)) (node (lf 1663171) (lf 7527055302971760164908) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 85222217662472) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513900345131228) (lf 12349243404) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15906218149) (lf 1144021520621748288) (lf 15906218149) (lf 15906218149)) (node (lf 1679563) (lf 8264961095818015064110) (lf 1679563) (lf 1679563)) (node (lf 68726792478797) (lf 101166076878884) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244303) (lf 140747555897366) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 1044936279626416164) (lf 13221666949)) (node (lf 105015777091751) (lf 7527055295275178770462) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 7527172402059630149686) (lf 5973401673) (lf 5973401673)) (node (lf 16577880243) (lf 138003205521488) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782210711) (lf 3441023) (lf 140753059119208) (lf 118209782210711)) (node (lf 12953559221) (lf 9150359772062875484200) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 8855446071655795523656) (lf 17114587295) (lf 17114587295)) (node (lf 1693419988264583256) (lf 140747554865160) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88859811120685952352403462) (lf 864786796906020910) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504451858498) (lf 9297978762848117375020) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 127553751547912) (lf 7986798663) (lf 7986798663)) (node (lf 141304358756543) (lf 129754720993292) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11745468585) (lf 1144024264971190339) (lf 11745468585) (lf 11745468585)) (node (lf 12249124497688531386380) (lf 9371846805035894243374) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130307900154029) (lf 138001058676774) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473695) (lf 12349243472) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 8781623046772594769956) (lf 13356032135)) (node (lf 136901614297269) (lf 9371756724247253647390) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509769) (lf 9298122883533751631926) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104933028069) (lf 1108004263844298840) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269899) (lf 900827138461597726) (lf 8560262135479863541828) (lf 1269899)) (node (lf 8523341855) (lf 7527136365566029725736) (lf 8523341855) (lf 8523341855)) (node (lf 827427) (lf 9298167931624653324364) (lf 827427) (lf 827427)) (node (lf 136905641238713) (lf 129754720993288) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11342766245) (lf 900818886352986164) (lf 11342766245) (lf 11342766245)) (node (lf 40136939708425) (lf 7896125292435443646508) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 10402529292) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304224751857) (lf 9932767246) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1974465) (lf 1117010363385823299) (lf 1974465) (lf 1974465)) (node (lf 15973728454) (lf 9298239972726016966702) (lf 15973728454) (lf 15973728454)) (node (lf 1957999) (lf 138001998348358) (lf 1957999) (lf 1957999)) (node (lf 3375405) (lf 127553281785936) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9961448981879698046982) (lf 3285391) (lf 1071947978161913894) (lf 9961448981879698046982)) (node (lf 516147) (lf 7896107270340352737310) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 9150485886046581620800) (lf 1810635) (lf 1810635)) (node (lf 66528440148023) (lf 140753327317100) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 303139) (lf 1144021518340046878) (lf 1044953867785797712) (lf 303139)) (node (lf 21475369022) (lf 9298077839840896450600) (lf 21475369022) (lf 21475369022)) (node (lf 1990819) (lf 9372062999808240975958) (lf 1990819) (lf 1990819)) (node (lf 2072827) (lf 129749620490248) (lf 2072827) (lf 2072827))) (node (node (lf 11611234443) (lf 963875879145439267) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 9372026947921477763116) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150666052579048063176) (lf 16845537360) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227907) (lf 17180524558) (lf 3227907) (lf 3227907))) (node (node (lf 1387141674136125476) (lf 1135039058432458864) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 7852466245) (lf 9298023803242437673012) (lf 7852466245) (lf 7852466245)) (node (lf 140203773485231) (lf 107762542051396) (lf 140203773485231) (lf 140203773485231)) (node (lf 3506491) (lf 738672807629848598) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597579) (lf 3457353) (lf 1153049058022850582) (lf 1597579)) (node (lf 30239992635415) (lf 7379472335485979164702) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 9371954894725486215220) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175194345) (lf 972886379418288198) (lf 16175194345) (lf 16175194345))) (node (node (lf 2080563207) (lf 3187075) (lf 130854232637520) (lf 2080563207)) (node (lf 9224227824150015983770) (lf 9371954882630858309662) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 9372026958916594040896) (lf 6510338079) (lf 6510338079)) (node (lf 135805189939383) (lf 12349243400) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229436549) (lf 864785690951942188) (lf 1153056759033544792) (lf 125906229436549)) (node (lf 5167947781) (lf 9150368781461153497132) (lf 5167947781) (lf 5167947781)) (node (lf 16443547845) (lf 137999849668616) (lf 16443547845) (lf 16443547845)) (node (lf 9335178535360133824700) (lf 17181081612) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 25841409253391) (lf 963880282359513160) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663115) (lf 9371765740242601426990) (lf 1663115) (lf 1663115)) (node (lf 68727060930605) (lf 137999715794980) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424537) (lf 1044925283436396580) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 882795692287361060) (lf 1006706695)) (node (lf 100617327796375) (lf 9150368773764572102686) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 9150485880549023481910) (lf 6510288983) (lf 6510288983)) (node (lf 8389566579) (lf 138004682096720) (lf 8389566579) (lf 8389566579))) (node (node (lf 963870386419851410) (lf 756694358199435294) (lf 1108019661100728436) (lf 963870386419851410)) (node (lf 16980091053) (lf 7084360464600666636328) (lf 16980091053) (lf 16980091053)) (node (lf 193520556818520) (lf 9298239987019668127816) (lf 193520556818520) (lf 193520556818520)) (node (lf 136905775554793) (lf 1062939679260966920) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6715398561535624495238) (lf 963865983540813870) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430052551) (lf 7896071249239915102252) (lf 14430052551) (lf 14430052551)) (node (lf 16577798375) (lf 130852286480392) (lf 16577798375) (lf 16577798375)) (node (lf 9445881521099197104318) (lf 118753162035212) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12953444521) (lf 1008918473160097827) (lf 12953444521) (lf 12953444521)) (node (lf 130306960629957) (lf 9150503890549486485550) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 1130522264866586662) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195173) (lf 130854232948846) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899020805) (lf 3228003) (lf 9076861023945032040484) (lf 4899020805)) (node (lf 136902151184565) (lf 8264961087021922041886) (lf 136902151184565) (lf 136902151184565)) (node (lf 123159866687688) (lf 9298167919530025418806) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135043461982863588) (lf 140754334449752) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 19059408908) (lf 963877533244899358) (lf 1153049061109858372) (lf 19059408908)) (node (lf 12819292335) (lf 9150449844055423057960) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 9372026965513663807564) (lf 1925349) (lf 1925349)) (node (lf 141303956054201) (lf 891820483057057800) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12416524453) (lf 1144013272338382900) (lf 12416524453) (lf 12416524453)) (node (lf 57730333745223) (lf 9371864818334892130348) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205487820872) (lf 17181925388) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304224686273) (lf 17181081614) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 3691405331) (lf 1144031966183538774) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192781) (lf 9372080992216517935150) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324271) (lf 138004280049768) (lf 69826438324271) (lf 69826438324271)) (node (lf 3522861) (lf 1044953870738718808) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1215997190170861574) (lf 3457393) (lf 1153040263003439142) (lf 1215997190170861574)) (node (lf 11585104751533025017898) (lf 9298059819944828796958) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827019) (lf 8265060184905422045248) (lf 1827019) (lf 1827019)) (node (lf 113039213253971786519593014) (lf 140753863925876) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1351843) (lf 864783498371137576) (lf 1062977062656868432) (lf 1351843)) (node (lf 1581245) (lf 9150548923247225389096) (lf 1581245) (lf 1581245)) (node (lf 7852597349) (lf 9372026976508780085344) (lf 7852597349) (lf 7852597349)) (node (lf 2072701) (lf 1071975465952673800) (lf 2072701) (lf 2072701))) (node (node (lf 8633859947400709554314) (lf 1008911880586788928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 6715425586424339398702) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150666052579047833768) (lf 127553751908456) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3514795) (lf 140753058463758) (lf 3514795) (lf 3514795))) (node (node (lf 101716973740181) (lf 1144052852273938499) (lf 101716973740181) (lf 101716973740181)) (node (lf 186924762021956) (lf 8855337974269622157364) (lf 186924762021956) (lf 186924762021956)) (node (lf 16040911023) (lf 1130522266879852612) (lf 16040911023) (lf 16040911023)) (node (lf 3440961) (lf 8707610882799672016918) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p35299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1419752a1861a03e429d8135067a087420186a6a4f3411c94d9043254240a402292a324f12046821853b01f2411c02290512532205c408884d113e1f3c3c2813500c6089c949c02725254a9640b928b02654a8e3c687f910321cd2950d0470a864a7e819929da3864a6e0638ff6a5330c3429b8405067946ee0d891baa52f06c40a15289a512118294ac38b08cd4a4e7fb91eb1f394a460048015041a024a947c009002a023a946c30304d54a2e42687cea513133482952878a8a1cc491b928589de180a93cd27900c54a0e27e8564a50349ec2b2527f8aca49f619d927ba3ee219293ccf9d0102009c047442f8f1a1fe440c833a86730c3419c442d885a11f421752778c62147c27c527588ce0cfc230514986264522939c227009949c61a7837f0aca140481f526f805600a4791526d8a6e102c19e424f909a1e2a126c24d0516093a935c5130dae15f2934c04700ca001a026c0f90099499e3e5926591161e5a931c41d0699498600680090175497e00480bc809b14bc0268134843718c436186a6842f086c1418216a4bb44ec0725185895a0cfc213488980ae461233ec4db0cfa21744508888a4b712cc2f78738a32f0b9c8cb5259a4ae2fdc1598b24a4af0aa415182a51655030e23c847305c61cf205fc0c3002a02fa33fc68d237919a629584ff0c5a157c432889f110e19fa331c39707a1175633484e10cc517462ea84df0ba1495614482810e8e1cfa929c8ab0fb722043ed47df900e1f7a928c52d0ac9493e44f88110e6949362918128a497161c301524985be091a923c0810179491626e924389be180a84fd09b213e181c84e52418ff221ba91fc51b22e9043e07b802f0306043a91ec081012548ee37c86f70ed11aa631886648d4b1a9427486a8828f15340a35239845a22dc3f7c8990fdd48de2a287310d4548d637c9168a4670c4c2918330a4631a8c3508245085148be11e842891072284441522d820605dc012522b8e62180a914cd430d6234ca909c04524251cd629d833b861a0cea0d9c1b30e6a180a85fd0bf0d6a42aa913c30d00a20cf2442c877110948960f2829ea4471ac48515221806e023a90fc1010a9213e290ec7c70f09486e25483d0a43322843c352178f8e219290ad1f71051484e186833b2423018c408920f913e1e12458c8b1116620b2906c3f9241722a4418c899106145063789140a41313e437d8635091d481e1c28576a40b14f42bc520384fe1fec45987f0a4030b1c17851ff8aba2b7244bc2a705e51dee3bd8896a3fb0aa438251fb86160c828fcc7bd23ef227c40851f588f612341e151f381ee043a382c6f10e091c0e37887028c671bec31951f1861614041b383208f1f1e3c3e051ef83220a7a319c633091d47b6280836b0ac947ae040808ea3d312dc174873ea3bf477c25f51e78df212bc34e873ca3cb0b3c05080e4a36f0b1c8db47278de619c439351e38566169c38451e18982477e17a91dd90ae2164401471d8df20b7425587550e7a151415c84930e3a161c8e851db89561be43aa91d985ba1cfa8ebc411107a1ed28eac4950e39474e1ce86fd096617d439f828d0b1d474637b871b0e3a18c428c84f8812302440068096a39f00dc1954775800e1dd43b951cd8df21a0c39e847d0c75472e260872d239344e4427479f91321e7a8e3c2e70e81471628a8328a387040411c815d02894706281810ea37f04040ac8239028946f6171873aa37704042a1815b0285134e34084d30ac946e60f28248a36f0aa417a51b5806e024a8d9c08101811d0637c8740a3630c4c07f8039004946be28d83bf066146b629180390659203e426880e8f7f22843df51ab83e6099a041c083053d019e06b8066a35306bc0d5829ea34f12448cec39707851ec68ce87b08f071ec43c1884f0981469637c81470a9215343a051a38a9a05128d0c0870175467e04080baa33b22cc427519b89de19828ccd17f0981465e37c84b30c021cfa8cac1010a9e051a8c9c74d0e9e1d0c64b5191901a1e3e445878ea31f1d243a78ce0a31b46343a3875119b94636669874519ad21d644588748fd312441e147818f021fa28c5c493057a462637b871ca30f228440551858a9e05128c1c84f107322cc41c51818f4e21423ecc8a70fb145fe4528850907f216441f483d8ef620f28bec80f109a1f128bdc495079145e63f388990f511cee37c873aa2ef202c4508866a2eb161c2e6517390f618428b8c7e7113222a22c0c4dd0d4515fe2bf84dd0b0145be17c88ac90ff1514351487b916222cc43d477d8efa21fa8abc2b122ad45b689c88a28c8b0ab4322516b84a20a4c0da51698206041414f51678dee0afc2e4871ea2cb156430947078de21c1a322c6f10c8a1c1a8b1c7fd0f4f229c3d35161a2a20bc28afc3170632123a8aec3ed0821456e08c819a90fb21f430a51598b3e062a8abc59f0e1145560f2817505760a7a8a9c6f10c8a0bc43829151914a1ff28a7c3f5091d45363c188390821452e0ee822ca293147c19751478f7a1f1e44f87c6a28b1dfc17b48058f0220128a1c8b90fc722043f147e191661f828a0c6110e1221f643e88a5914e229289fc7fb227b22cc3d8513b91761ee642c87b8a27322cc458513785ea1dfe45888b30ff50be63bf87ac85ef0be413782f6a26b0a9c06d5133893e0b240725131858a0bda897c39d079d) (ReplayFast.packedGroup 6 0xcea269c86f1122134a96cc4ff0d6a49428dad1ed0aca40fc27f904f041a46d2967c101259d4b5e203833ca29f12441a68015072e12a48a752d180864b440809028a5ab04dc357904f20a60834183826ca5a3010c02090291fee4b3e11c8888a58714b493e526f8a9a4b0a907d26f00c51e4e9078792a56f00dc8f552418f1a49042b151c78c02471a824c49107ad04de8249033256e04da8f7c05523dd21e618a8055084a0d322f2c0f90a6a068c2c1813510f217928e5c49d23954b3630f857a90e7228443943d7872e123a1e9c3d308fe0f5a09bc1372065493e44f8792826f412409b834f249d178e2f188798fa21fe443c47f191661fc413f44d78a82135a964c4e70af104de9628136a58f12a426752a7a54e0c82962c009002a023c7ce52c18a22161c30b85cea57b0af41084137826e3aea958c10111114aae349824ca5530c4c19752a780f6499440a52a18a7e15e294fc48508fe109a405c80b11420144964529d840e09b2949c23d04d54a3610381ff053d4a2e1cb83d4a4c70834048524f82ca4b3a8f7c541062a0e0c93151c389d613b401247cf846a0a7a358c30d044e49b49598505a516205a26bc515258910be82683218a660cea09bd049026e4a74217814909f60c842a092d3249e15e2190c6b120a210bc8e190292066010c0a484d12086135c96a84e90a7a413419081492066135c312857f09f60e1481f850b209e4aac82944d7a0a2010c27d84d709a2367c82585050a0e413c81f92c109d214f482691ef208e4a6440b884d0f9e4b3410e928ca4f3083413451ef86260e142bf8665238a197c31482bd23a91ac62179033029213ec2688d9f0a7e4b442bc857d209618a430f85050a0e413c81f8631070a0e0482390430d62086c35184af23b209aa8e1c42f029213ec2a185790afa40cc8e18ff723de493e81f8507253e412a8f7c385257110be94e842e90230ef424746a98d0613e2217c6a9258e410c4089047008a10bc9498062885f1344217481189a24ac2354d04b0a0e40fc35492d302ca40ca354d04b0a0e40fc27d90430d52150c29f902910224a9c7ce46a9808a412c283903f0a0a413c26a84d10d52411c927878d0ff2206494c90510c6247ba927c063018e009c8198ff71f3a083491e51ef89aa13443c6878b0ff2213440c87cf067a4a84201840724f240a2354c04525520e14031878d0ff2206419e840308c504de82481370d5114de1c0857a826f4a749278511029204dc2a092bc826f493c96890510292410c022853725aa139c2a1853d2052413481981370643411c94c8817109a1f3c94680f9043a4b3209bc14920664a34312857f070a40fc95480f920a214dc022830d0a22367c6ce821d25ae067416f81370f921f4445087f910162064190926d07423fdc2e78235033247ba96bd2d720a52176450885d09b54b5e6cf8d9d060a076413681990322079414f82e3099a1db296ac51102924af2968c511029214fc3128578a57704040a2524fa53a493a443c89f110d493e927854102924b4482392d3207e4aec2bc851307ee413a969c541070214542be52d1a49e05241c192cfa57615fa927d24f253b4adc819524fa0860114825814920664a74814924f251a14f4826853b01f2087439a8817109a1f3c966c13703463d92965c20d0cc9493e0a4904b253a40a429d924f208e4a34358c045043a031c7fb8f9d047a0c0c828826d253210141068817209e2134358862d111e1a02927d04b253a493c81452c990261cd2927d2a9008a0c3479192c10a2a40fc1d88321249e2022960c579257718a4829529d808a0c340808543238605147fb823b20a249b440988a110164a7495cc0c7208d4a7618692a91f3a4aec81f929b8a2a4a9a925c07b00ca3c8a354d0491b3e1aa494d85412582411c96390330dba1b34828929d205203e4021853925721e2c42687cf026a04cc063821d033a3fdc7ce919f01d203ac39e8f6503464134312924aa53b150494e52c7a06618942a0851102ca15e2962c3810aed4b0e11d8144a58315041c192c10dc240ca960c51125894a6e824929b2052410c96192a9208e4a4e0639292a53741242a192c120661b848e1929b208d4b0682485430d5214449609032a58b4a7c2bb52a786264a9a961c53b24254b060ae92bda53e15e2955c70b0cbd4a7e3119052a4f31a9c1228ff68d53412482592792556411c94f9029008640cc95c92b70d521e1c450880b257a059457552bf884a4a6a354c7871142202c35492bd870240fc185802d25770c841d88f228d53150435490510d62413c0b2926a8d531ab4354903f0a2a05942be52b9862a018c013802d207e0e0428a832e8d530fdc354904f041a3e7294fd04b2556411c2a0929ea56f1b7482952b58f4e1eca956c17d053d486690c880a8d530fdc82785130d514aae2a0831507060d3420e841b1fee414402092ab0f1a1e2c3fc884d10f21f3c956902901f214e41138134a55b150418a8383069a106c82892ad20661b840ae8aeaa55b0404356903302ba050c2bf819d0c0a17cc82685830a62178a93cd049208649e49569048a54f00dc95352b381f214ec09a52af8a86470a956d2a9255a414429b9212a55b4ab481492af047640ca958d2a924254abe2a1810102b60512956c04525524a8e9518062a557018c954c027005a40fc1898515254f)) (q (ReplayFast.packedGroup 6 0x128439348498a2a481a089c0f70225044607b8110826303e4098433d861a0cf2099c0f902651ca637987288e5f1bcc397472b8de61caa403c6f122ad1c2637887088e5b1bcc39647bb900e1eea3d7c8070f5d1e8e40387a28fe721643f9483590b2215a412c85910691fe642c88248f231fe43c84779909a1de240bc84d102d1e66426879890472204411481f9102207a3eac8810fa9207644c881c8fcf22643f347d391321f4a3f2c8a70fc91dde45387769043229c4104585916616123fac8b30fe91fae45987ea9057222c41541e39142078a3b8c89f0ee11616438858489b7218c26d484790c2136a422c85f09b511c642584709087211c23847f5908611c23f9c84908e11f96422847084ff1fd413f47778fe609fa0f1c7e503c5001e3bb80068ee31dc400347798ef2001a828c4ef0b990c860258320a09f0144959504d81fe4932087c509021d412e37c925a8e6b014439a504789564952821c6f723a940fe18991cea0671be48ec5029862647127fbc053237d022e06a808a8c771bec31d417f820605fa39cc6f90e711cf637c873c8e7f1be439f41438202050a0a0c101028104a607f8128824f03fc093412381fe048a092c0ff024904fe080813e86570c4c195433186260cc22c7c6fd0b1d1c6e37b871a8e331bdc38c47178dee1c5a1a6c315069907c608281f087eb0c641fa412181fe0482076c0d301d91c7e37b871e9f3b0ad4383432d86260cb2194c3130651108e02984229ecb12cc8e348798a9621e2791c053255d3aee17191e69b3f1be48f44d9d80ae46524cec3132359223e24a9166911b0a4c1468248866f14b41869281066d2226388876a826b14bc07c842f026921de0f9809090df11dc1ea486b8c0e157a3e8c47104fe1f44424482f80ca01ea408c5870b951fde16f91548f5b1eb413f87d190b21fda3e6c7f90fa11e5e1cb83c68ee7485c2b1442fa42e1592211c101048a468a197d27d0ac504de93d856280bb121421840419d7601040a4903300ba0114968904280bb3aec09b8041206636746cf8149029e40a402e80570a9e4bac0a2405d826e3aec020814f20520404819814920860c34296836300ba100c19e881511161e5c7ce832f208e031c7fb823900a6467c09f80e11eca067403f432f9d7604dc02090331f3a410c296830d06c60174201833d102e2134447814f20520524181832f20a2108c2179291209e18b4340821d20a61b7c135442f9f3a3aec09b90430a5a0c341b1805d08060cf440a888b0f2e205c426888f1eca10bc0ce924a885f3aec09b8041206605240a7902906060cbc82884230202050c09f84e909ba0874340862d20a6413c36f92ca8847010481981490d5a4b5202ec1371d76410c1b18041029e40a408090330292017411c8053027e10bc40a888b0f2e04dc75d8041029e40a40a48053020240cc11c813f1eca067405f80e100fd0176962805c865f08ec367826a812f040411d854d028101767fb8ebb257204dc75d8041029e40a46ce8d9f029240cc7ce9043061a0d8c197905124da204c450805d0aa6102c3b98423071600dc04b92e302891e3604d80788f170e5c1e74145820205140a182332351025e10380968847267422f80f11eca3c8c53b809b24d10cbe080926e80833aec09b804106de40fc1898377208e0d8c821834f1b3e36748198f9d006e473c19784fb09c2139426e851b0a3e412c82784230806106c20e90511fee14ac94486af0c5a1a0444688770f9a21ac02685612052181c0ac8057252e4132211d14f08bd086e453882e80833aec4449029008604dc44490290a5e4b7418a821b0082411c75d886f1f3a1e347fb8421084646bc81f878b102146be09b91ed0f1721b4426878b241d21be09b86b3257e4142408c037026e367c6ce8565250613ec8258331235e204210dc041208e3aec09b903304364a9496b90510a563e7404092df00aa4b6c8d99029043a03e402181350fa21fe443791b4a5bf3e7409b92d720a214ac952821b206601048238ebb0aa6410c1c780452532101440b89a119662b9c426825b10da46cc8f68565001240fc27d832ea5b7056496752d7a54a40cc75d823d1f3a46cc01e805520864b6c90752a58f1a3fda938d16305dd1e360209047018e3aea10dd0330082411c75d81370d5a1acc35a9051209e414c318878d205214bc02180c71fee08f410d92370a9641349529042a4c70c3496b478d8a9a08ec10d44d38c66123c04483f480833aec09b92dd24e2100c20d841d20a23fdc020903324c64a2426987f90f1a483a944c21d044e40a40ac92b0a4c704dc93892dd0836414481986af209e498c7ce44d38a56134a938d2dd1d7640cc938804325a205648145271a0664b7409b92ed1fee4b7c94490510a5649c47ce52ef81f2068c099527180aa04dc8d9821d047240a407c81350fa21fe44379270a5db40cc96e8137111240a4297928920a249cc3e887f910de4b7c938c56524e213fc82786d908c5222681992dd1b3e367408080570a9e05644448143046646a4975cf9d25d3081c04852e781f204d2952d2a51ec94b7682192dd1d76011490752e5857a0a7a96ed2dd20854b8e2a483d2a5c306c40a352a581f20c840d192a4a51340cc3679288a5bf1ab4944414780a604041228146885f06c421752dd9d76011496dc78d0ff2206409b88918a5a) (ReplayFast.packedGroup 6 0x63c2c6817e867301640d885490292050c02b90f502823c2419c84df0c0612cc171873d080e448489385170a2a417c870802b21760c140ec8181220a3d441d6806523222052203c059036215240a48143001205047848e751ce6054485d905f04660c1498a930b03b10ce602c81b10a9205240a1800902823c2473a8e73067244840a890bb20be08dc119930c8673052402c912d2409051602c81b10a923e040a291212376056c30f805700a6050487a9023224e10643c387850f7e47dc976920521ea3c247c0803f0672101c97c52ed80b2187c78484fb09be145c301905f09660b8c01591f30e7a060485d830503b1449e784834f06ae4c842bd41459f023c240a2933108333c249928f50828b3c247c0803f21763c243c291f700b206c42a481590286015c87a8363112101668938059028a448420c92ed20be4c8c2818529265d4c8e784886d049e4c8a992c029007e018a976d127028a4484992933d22264d04127886d08323d448938145224214a402c8f09234a158c87084fb00724cb497690f4a67b4d04127886d0832449c0a291210a52016499f90e10a4600e49a1856309fe4cf29a1d127028a4c9489053419e124c8e99184191e123d44014805900c54bb697692a8a67f0fdc7f79129006a083c85d852102be049a99cc52326714cf685d91292677057c1058126a67300e495453378052018a99ac86d049e018a999c0290a52182c920d24100c510660a2912126623c2220bc419082e123a998c37522094cbe2b193258c16441298ec1a307954c660409318826f14a409b5313806e4522988c38125514c2628a93128f1b1e34784530582c6145c969c209024d05160a28165217514ce28791fa8a1714d4014931c828b3d4402c91271e1244140a2911306e614cc85d80590a164c1498892d2828b142c0a25305a20a3d4478490e1078a0da4982512da62242ea285c50b20be44141a78f091ea200a49928059224e018c3c39187102a4cd487048158a1e46ba285cf091ea2016440a932f220a4cc487088152612145c7848f5100524c9402c83ad00c61e1c0e891870af247ec285912d0da244a2998c8152612145c7a88059224e3c249989333266b0e04299d0f50a664cb2999c1d10af54cc640a8f5100b23c24997c5270a8243d4996c02924254cae1cc858ea65315042bd532783ca092a984c51726120492992cf09264700fc7c05231a4621e12990c51521c14c7e29a8043263b068c0319317a43a04ca0a2d1db225901660a28058902b205485d52f9a2261b8485d4145a63a448400481491e120514842814b262d4a762a086e1070615f20a2c5431e1239d473992f92046031c85d8fef2226051418186e125394c767848151262f417c984c0351fdd01668938f51262e016240acf09263a444c3708815261243d298ecf0906e6441298bc0611e11205678492d321c21e361b4910480b33c2401481491cea39cc02c931722424c6c82f80f70296421485d85431e463e048118065018e3fbc889929b06061b84870826d0616081c0a2805721ea0c8440988150eea49943c6531b8292145c09390bb04123fba98bcf09029239d4739814f02a2421485d905f262e00547f793198412023298bd315028a1374093812503fa063c8d4829f046e04fa98ac195040a0482989c38106594c4636e912ca61f153c0a1530d824e0494102930b831e0a7a984c35d22094c1e41583e4a60b0eb45725303a3f645dc2b153019062210a97fc47308554bf628b8124a5f71efc4338562a5f33c8c85d51d58a7a475297bc523024d4bd62918124a5e7044482f52f1895a4a2a8c8d19100e14bb61a7837f21c2441430591a4879714bc0a78132878b0f1423b83caa5d746741cb8473079d46b68d69166a5c70b841255263809e498a96fc65109f14b7607080f4a5b3213c25f52d78f5e037296ac4bf0fca2142968c54d028501fe0be84f880fb11f424283d4800301fc000807ca59708e405f5215a42a0cea962c483091a0f4295fc52d0a0249fa95cc4e70b954ace25a80eca55f0e8c3fa4cef88a610fc67752a5897203d294bc53d0a22185c2bc52918a2215e2944c4b908c149f61d591f0a4ef471c1f2526f8c3e4812936c5130a7e1afc2bc5269872e0f02933c2e3053d496e2498716a4ab1b4c136524d8f4e44d2925c4fd0c1a157a919c7f50f4904de19d860b026d48c68fb8734a44713f43068562a41f12e41d083e8a2cf00c48b34a77a41e29dc0508c38a41f029c0518a5aa40f029c19e407b8f2a01ea8f4c4b505c203b28f3c28104a1001e003807aa3c7145419651db8db647028ecc53f0d9a15f28eac61d0aed473e0f5808a800f499400351c7905620328e2c51b0f2d4706314857ea37f12dc07651b58736019a8b5c2df22d546be1d691faa35b45dc8d2c5010ac5468e2a3834c8a0b141482751958a2215da8b3c3ad23e1453e8a78734a2b311f424283d0a2af1454954515580f6499c099514f90321f340995053836215240a1489f88e6227a459c4a90cc5229e2a7834c914315041a6489f88ee0f42269d15f09a522662a69230828b05640a245e580921792445c039246519a63578668910304048d2487185664562431c35f25b12186189927690bf1b6496546b180a21ac242cc30d24d9215e3579222836718840d9484d81ee4702425c6f123c51c7638e91da8e4f))) (q (q (ReplayFast.packedGroup 6 0x501e6e2814f1cc1471e8e391faa80b13f40a78562a2ef157c8bb9166a8070ad43845401a27e0bca987c057261d4ffe3fe82eea7fb1f6c40053fb8c36484e246848307a944ee2529213227647929fcc017003214f49f253f79a520d6c69753f587521fd29f4c5870a920a3c14a851127d24a5c90f868704954fce288857aa7e31a2c21352fb8a064bea9f7c315079d4fb631185789b531d0c38d4d839b52379473a8d829b1f3c8c6c753eb8ca218ea9f4c10102ba4f929f3c0d301e94f9628882950912161c94b84f90dae1b3431d519ba33617323c7c78f00e1083e01a820ea7c71b3469053e1a7c20dbc1ba8df6a7c334bc1b38d24846f011411b53df891a120c1e753dd806e48f29edc04506794f6629586b30ac94f5e06a80d3083a02f29eac0d5011d4f4e266830701e9470e06a80d723854f461d8836f23f54f3e8fd921900c54f3669280391a31355e16482f29aa7355c1d783ab1aa5355e6ab83b11bed16ee10581228b5f16bc2dd84f8a7970b1411482f30fde1ffa2c5c6fd0b16123a237c0af016a0092107c20f08dd4f262dc85ad09f14f1e32a865d09f14f1624e91ab239212fa9e1c49b093a32428d5c2d123554f06242847f085506363d884be831306341398188a77f44e49c885d707b10176256805d07b10b6e16d82e90ed94ef68678ef506ae439a9ddc36906ce3c1a9dcd0d51dce0dd486f53b78c9a1c14905d20b20b54ed620b83d0a7674874973505b87da10ec1fe502d854a4de275fcebf20b6053c816446f8a4204a21d1c46f07460fea9d8c2e7275f1a2c257873ca75b1d2c345904aa7571a2c7b25323a646212a9d4c5bf07814e9e09c824ca74b1d442f8939ea747201423853a189561d349cfc2e70e7d1dfe3bf872aa73b15340a0539b857246229ccc16b0b4201bc0c5539782d604b40d3539590f2229c124536da6da22a29c9c5dd27230b5c252872ca71f1df430a538d895e40ca0fdc2ab021207ea9c5c51d024943d628c90f50b9d4a162749284a33f08e4029919ea713105c2315387896640ca9c2c51d02454e0e346873ca70304b40d2537f8bba1ca29bec16b114622ac3f087db0efa069c0c3814d0c1d1f763ee82f901bd4dee43c83d2a35712748d5537982d6062a9bbc64d22e14dd62f983d488230fb421c8410a6e71d649b8c6590e354dbe23483fca6db20c41fe536b873e019a9b4c12b0cd609322dec779108d16c62de85b109f14cee250933aa6cf0b2c3955365915e4c129b1c2af0c9a1c1a882d10508214d1e24982bf09561d1c17191890e7a1cfc2da9346a67b0afc99e53618ab2428a9afc5dd0e594d7623f83c6a6b70e8c1fc53598a364aa29abd1610e0d1e060fc8781106d4d5633580990499484e2529212a2271adc8898706a6a70bc49a8d1510e114d3e15f8759269b124c38d47f98ff20eca8b8c2af22e21c1a9a5c7ef0f694cf6249933ca69315240a053478a8a47429a2d1390e594d0e11d842aa6831ebc41b533f900a227299ec75d26594cee338872a90fb21f43815331822a084a997c34709f108ae096822aa2e717748b9532d8b824622991c8ad106a12ea990c055233d45ce8b9872ca637494c0c3531585aa0b5c51a5171a2e207e2988c6430e0d4c3623583b6a60b190c7ce52f98d6e4bce3bd88b6a5db1fcc45d52e590620fe294dc67b0e55484e16891ab8ce61caa894c2ab224f01bc06f51218a7a15ea889c77b1151441641f88ba8ff31fe445650e191521dec35d50bb8f4e1e72842d17903f5417e01a8120a04711540308efa9fdf0264335824a9f03145c0914f518246048426e8009028514de28a85368f1b144c3c64f098cca197c0f292e48fa30fb43e848778a0600ac3c387850f7e1f1c426811107960aac0b5827f8a5e010c1e592e703ba0b340d487e304fd1e3629e861d0da215e2134c4ab0e7901667848059210a3fbc134814b204600d482f4269a1761e347848f81007e3d44870802d00c6093c43687850f8e0164842887725ce087413491210a02159435691050606099a882d0bb0f1a3c247c0803f1ea2438401680630f0e1efc7f781f304124bca134c059210a3c247c0803f0f1a3d44870802d00c61e143e3887725ce087485d87870f7e3fbc73a910502ca417c134850f03e6044243bd0bb0f1a3c247c0803f1ea2438401680630f0e1efc7f78059210a134429791211cea21dc82f51058dc21b5c88983f7225143d627786648f1b3d443c690e0a0473fbc02c90851e12052c0a7905f21764c148904f519ea243d48908fef006e408c8a4912909fe01648428f09029e3e04014803f2552148c82f91270f0e4412893cf0900521efc43b502380b2421478490f52242053c7c0834f264a1e148fb912722260dfc8115127869e42ec02c90851e123e0401f90f5224214bc0a793250f0a1f1c973821d049e21b47f791270606159435686b504ce083489450f59e1200a47f7803700b2421494d9113235643d429d83612426052c98d905ea3573fbc28a8037262146463fd82f4a25b46ac088512789f6140c27f905f225200e499d5105a662018a811c73521e939d601a930490ef21dc0884419806a14841078126880f0dfc95443398a3e0cc211bc52d06c600ac0a2c5032481016602c85491f023c2473a8e73036205140a481430282004c00483390c3e44840a890bb20be08dc1199315053e) (ReplayFast.packedGroup 6 0x31469b83d91a8e14ac02685870152035414a84891a8618ec35784ff0c5a159443387bf110635bc68683130a3613e42e6800f0dfe193c0f980951a29343669b8d470a561abc27f856510ce461c6978d2522ce34326bfc3d9009a161c0628d37052a12241a793f7062a4f8428d8d7f0c7613e400793589aff4c4c68a44d989b234823b9c773026510be21781329adf031469b80a9009a06040cb8d0d1a3200bc426482f927618044dc43d99a96031469b80a9009a363c0ce81b11a3a3444297804902661f2c932882e818b013428886251afe34a46b7853d018a0f641a785770d9634cc1ac8d2e87b301340628d6f0a7a35fc69483d91a3a01440548de11b4103166b78d7f1a520f6468e8d210a7a01342c380510c4a02a4241828f02ca03149f9873d069e36c43014d6f9afe4f7a1eccd7f009a1234241815b1ade0f626bfc04d091a120c6bf815b1ade0f526bfcd1d1a220124026848d09060f542c38df1033a18046bf8d191b4a37946c5482f905e34326d2c0a9009a0d3c1c0833f1a4a37ec6d287c89aff05846bf4dfb826604c429c821d1a8e4f8c3524df1809a161c2a086250a22120c14786031bca34846e280c50e79369601991870f7e14cc6e883a1030236926f2c1651a4137860ce8d8f1a9537766ee8e1d1c2e0d946f84ddd9bba37ec1ac8df69bbb0d4c1a88e329b93143c0198dc889a313442e64dd18066143c8f94dc9a3f645f48f94db1833a368629d914e9b2f120c1478295091218ec385873c9b1f161c39886190c05360e8cc870892c7095c05f485f8ca618ea062c5110dba4fb2054c04d018a02a214cc70b01af0c143b340c5890603142a089630bae12341e740c58532035c0628d810c4a14440a485790dba217a062c0d70c4a14440a4828708f6359c0cb80351ada363c0628d970af21b7438d8d829b2f18942888d969b1f14440cb8d6d0c4a363c6cbc4e723ea173a6c7c511032e048c6b686250af219646c1d1f50ba1258e06b86250a2205242468287090611ec4b185870a7a4a5c9f98d7f1b021b5c36e871b0b960f441c0919c9aff14f42c386250a220a1c14a80ff1ace065c01a8011024617349f293c70429258e06b82991b92052c6c140d792c605246b780d71ca20a640638d8f1bc935be2a190530362006402993e90281258e24185d71b810a66312851102920a642a185791ade0a644b18d1700a646ec909496382920a642a1848d0906258c958814103620f624b1c1490132144431282990a8615e4147829527c6092a14ccd151b2e345c68e80d71a66189428881490532120c1478295091236846c08dc5085609446a382270812314c6bf896327f234fc3a08c590bba06d45ca4d7f829218942888dc51a8e035c69980371a4a35fc62a92792451365e0a48d151b2e36046d0c0351acd365e06b8d330c4a14440a480d5090612240698dc51bc234949ea8009017a109c2a085791aff1b5c1fb8d429adf1b746a54d6d8072359a268c70b1a9503160a48287052a360410a81971f0102a602681490152359c01a80c51a2a35fc0a78d6e818b013405481491b2e035c6b38035018a34546b680c71af102a60a4848d0906364c05484d0818b0354241848901a6014c2118239259e109c0624d979b2e36846904d978292359c01a8d7081af0524246828708f60a5406b8d970a3a359c0cb80350072048c1e182151bba36c46e84ddd8c4a369436a92c89ba338146904db1891a365c0a48d670012120c2684d9781ae34840a480d71b0212342418da112ca0e0c1e84d819b2e348206bc14901ae3604288929d27f24f7a6c0c14901ae00246b380a9891a120c0548d9290bf36c40a58dd081af052406a828708f6035c6c0885f032e46c42dd91f527f6174426c871a90bf36040a4828708f6377431286e10afe15e41c284e909ce470c8fa85cb0076136442f871a9bc300dc9ea4ddd9b26052482992129b8312341ea4d818292137426f851b0a2214748fa8d930286071c26c81bb1b01364e6c98de11a6d36d634e82509b2f36d40a58d969b4337740a88d969b27364c6e0814b1b41364e0a781511b2538166ee814f1b69378668e814d1a312596312854327e5258e06a80d712c625940124dc58d9a4a826d2c6250a22173a6c5c6250a224ca26c0c28708f617442e785190e35359e0cb938a809b013471d4d5b81aa035c0808057004934ee1c091d489b3034c9e944d1a0a60f52026cd5b009a359a097c14b00c501360268d3a8153015c1e8404d9bc20134246848307aa0564246848303624c3c1e8404d9b8a13640549325243a0132054c48d08f60f1c1a7837506d239848148e04809b019401f8dc51cea39b42688d8b00524c943c38785049e461c8fb80a910da1cd4712812f25ce013429c8e6100b236046f0412f833a00a4246847b078e087409782271bc201646c08e6122ce38144458da52816140c30285651cee1ab49434d818a8e187c0b286cd0a6e15e470284fb235d13466e28029007e360472793250f0e1e148c391f70e6a389426887c725ce08748aa44d189a214bc29c8e611ce621e41c091af1c09393e1ae837506e6389473091ef1c9d45563c291f701aa034c39a8e2500aa02ea73ac1a30a6a45526c0cdc509b3501c0a58de11b4a39d46c040a981f2493c3e38133026201dc26c80a90ee1502e0a583750a5e0512a04c4a501cd)) (q (ReplayFast.packedGroup 6 0x10ec8ae5477813203b2a3ac693016e092aa39c0a1045951c61719442a8df4d24a32546d894a4792a35c3af0e1151a68ac8428a8cf4e746ce813f00a610b2a32cd9d07a5518e760814d1e0d5166174874b28851fde0f2942b0fee1beca2c4881858a0bca0f3c4b705d22202040c1e701020842a1dd43b18bd1c1e1548706a8c31a743a0545f8bde1d02a2ec5c10eae21aaa2dc5d725154dfe339937ea8b307943fb82df0dfa49e2924c2bb24920842a2bc571071d51563a1868d01861c6aa29c65b022e085aa28c17d27bd4f5e9eb8428a89f19ac3a0544d873a17d42c741a5867e0e22073c1a508da039aa25c70d22be4f1aa24d15f23a1511e146819aa88b19ac82554438bde507aa20c745232d50fe259928aa87b16fc821543b961204b45e85439867e0f4a1ddc31d077550de92e8e1c9fdf38747f780e4a86b12d4a19c5f3251550c6082821ea85f17c46cf508f8762423a9aec47326b94f8630093e0a85b1bf40bc829ea8570aec08d865b0425069689e87e1034a1fc2a14c5d725e1348669081a6a84f1a349fb54258b3e05ac0c35423a4e2036aa10c65b042d507e259873ea59344fc0724d4ba592352aa0ec2b5283a036a889c643089e444aa0ed16f1f3940b6816941b8fb61eaaa0cc3230789505e0298142a82b197c10a5413a27e038aa08c2c928023462a07c2c7059228eaa06c57525f9502e22d91ec91032204a03c05301d9501605380cca7f3171c93f53f789661cf29f7c293050a084a9f6cc510146297a9f4c1e90c7527961098215006a0492492c925125213e24f0c9e113ca13e29f2c59f16b14f8e0f4865323994f8617392fb02eb05d46d281b7084606d29efc39d0b1d087e0f38024834b069410f80e2a5c71a6c97153d7890a0f3a1cdc399073605fa03fd16900fe0a7a9eac2c9058a297a9e6c2c727994f4e8b182f6a79b0b145cb53b783d20a7a9c5c313062a0e1a9afc4e109ba1a9a43ad24904311f0643a87c0a6670a7c8b4817909f14cc618b93eea6170aec0fe930a8037006c0605147a28e044231ac63509f14ca613e81a6a63b07f414f52fb896e0ba43a052f58bfa13e2971c69709f14b263468f64a57f0b8414f52a781564a8625180e4a537167438452979cee0e4293fc3230a4949e627c9229027a0922924c29303350806100819aa4531a1c34884f8a43b17a42f684f8a427079497151f5895a0f528f6c33f085947a61ba9332a3971bcc8e54d1d89523472118c355046102561ad80949ceb012473a42998c4e0a628ebc52f280947161549352a387012c95351ad86ce46b2285c0490a1546fe16a935e9b170e5c6c541338a5204ca062c4ff018934ee28a8d3aa3630abc9db51af855a036a8ccc2bb266108de0a88236902b010c98e46f5805e20522c2c6f50b09078e07e81e2a2fb0ac48934e1d894a38726f2c2d11bc94556254928aa2a712a4694486b857a21aa8a7c2b501b9158625985609b1f12443cb4d5b8a42356a299c0330a6525962a28d8e90b3056c4b245bb8a4216ea29bc5410a6d101e01b8406809f013c42c50bf8552454a854d0bf0d5e1acc8544da5896a3692826c51f026d39de01c92f4914f015c4534e7380724132736c2d7227a44e42528e1d01ca19ac04c842a9cc30f7c2604e51855a393e2298e3b897e38968c080da9c3b0b5c3954e17856a38163d380da9bf70ad406d4df1827249226f2c4a12535378634386910b5d1dfe25082cb0ce21dfc17b4db189560b8c39e4da585ca03b26d0c49d097d362e8e283c29aff12cc174874126f60ef26b7d3ab1a971dbc8cb4d47814244ca6a1c49b097d34fe2f88d338e96367a697c0b723d134a624884ce9a4b475c0724d21a2721ca411087f09a3b0f5423b84ce9a33128c05180e49a2f0e5c24a85c9078d345625f8d11a3921caa441c4b705d21cf2435c6590e311e0e2f78d9e8d530aa498845618bf61a2439c455581ba1ebc45787088a4f00dc9ac44d98b92410a268c5f509f10f663c180e687971a2435443bd85d246fa1a5c3bd077e123a118c52d0a0208c42279250846321948fb843b27b508be1188277045d0cee02183ca826f00dc198413389fa21aa062c52b0d5e159201ec04d007a189c6a5409580a204da01ec0c51a6e02a404a8527026634a419d803d27ee0d2c93f80c51a6e013404a84e709ba140c27f8d191a86065c268434b8266031469b804d27ee025427384dd0a4e0d2c27f85551a860f64268434b8266031469b833b27ee025427580a91a5e220c69f85451a8e1acc69984d91a950cee0998d29069602548e18527018a34dc054848d090634bc1ad83cf067615142fd8d471a421abc6a1434b8096344219dc33b257e205c9e6886d0a064942099c095069602542a38d3f0a96351c2a78d1d0a4e031469b80a9238634549eb8d330d6634440d1804902661f1c43291ed279a140c697860b0ac1345604a91c3004e152c6a3854f1a3a139c26e80c51a6e02a40268d1724e61f248c387bf1ade173c1d08d2f23e2349401b8d149ab7057c2dd4d219a42013204ac095242534863568d4b05323482686c15f0429220e30585290ac621943e38009007a04dc6948d5b1a3a4bbc68843d9818a34dc054804d032e35bc97d8d18812b35fc6a580c51a6e0f646a3804d0b0e02a404a85190e1617340cb8d6f1a321efc281886727b2136469940959afe) (q (ReplayFast.packedGroup 6 0x2a7aabad2df2aea0a0439e541b80de1684a0d551b85a63462994c7a7235d1edea8d88b8833f51b43db87e30bba04b4994819eaba717749cb55d182d6069aae7c7a72b95573608481dd03ed572e15880daa10b42148d7555faabe1f5aa91c3032a45067e16b80a1033d490e902853d2485572622780cd0f361e743f587a7045a09c406d55c78886571605195011a31570e3d280daaa93191caa4516da37e45b494d55c18f4a46ba0cfd34b28d9038e89e87eb0fe2038c0cf8228ab7f45b4384552381223f128d8c59f23614fb6a9193eca2eb14448ba55bd8a421982addc5210ccd521e6499487192d514e1309452ab6308f41334241848256c231ad15f0c6a123aadcc5c52b6f195c38c55b58ab240daad8c0872b6156ce21d8c0eab6318dc0f8422b825a4ca411555af8a32199aad6d1371bc956ae97986b8ab53053477a55a783ba5522ad2c0b71b49568e15182f4ab430aa4384552d985a54b45f852098a964822aabc72f0cd6555aa39d46d0ce61ed43f79472a9c705ac1558776a8e70774a39543785ae538a6f8c8a5253504e616f813905ae12946f89437049107d63ec877703ea061aacfd1750b0e55eaacecc2d2a5b07749bb53e5a7ca335c5b785a119f94f96a96859d27c954b6a968b6a89b30afc26c559ba7a646baaccc2bf0ca21c6aacbc2bf053d55261569549235d565617184b32b1217d43a0559385d21be40699169231216d4a24559188865012ac7c2f9235d56368bc91aeab1707743d641f7855a07dc8d75589896613e497185fb0e81561e31c83f103e154ce16b9532ab0b07b4124486f88e621baa8fc2cb2a3d544e1f9863aa4730b44a89867b014e48e29e5c1dd2795544e2509512ab070cfc1c75581855e4a6aabfd1af22de4d8aabed271235d555e13e81db2aad55ee26e8602aaab029caaa5579858a0b2c630557781460332ab8d1392ae24e42abac3cb2adb1254ab65573872e06c41ea55718bae06d2ab7c5910c1d55b62e1956b8cae1c5aa30c2e328c14b7e24a90430e3616cc2e192deaad3150427c5567892a16fc3cb556587da0feaab1c7450f0555863a1947caabf44e48df541ba6f2506c893555d827245aaaadc2e30d1a1d3c39e542785c6509a9fbc2e30d1a1d3c9fb54ffa9fe1ea2aacc74b28f9555e124812b034d5546aa891aeaaab0b4433d92391bc9466e28c919a824f145c09355538b220f12aa8c7af115e1912aa7c63d0dcd553630f8d9ea54f0b3c953554ba73a4d243a052f780724bda0fbc7a90fce07daaa4d17903f1551eaa38d030cee33b2aa3c6730cf633a2aa2c4b526d6457c0125543854a061a686cd0d04314bd62fb92f4aa830af4a74871eaa7f47aca8c553d842a00d4109553b894a0b5c072540985ae5022a9cc7af108154de226844f197154be2ac952f262154d6289865f09d215e2a99c2f3227e51b2a98d2fb047a0ef2a97c44f0c864382a96c5a719a554ae25b9529872e18041ea552788823222a92c33f28d312b4a345523814e0284547552189de139c3535105985a441464c551fa26e1cb2a8ec17b26d5546e3be860ea6974d2c1145519842253e4092551796662dc489d8b6caa2b14742e655138cf61cba93cc1e50cb6194c93c52ad8dfa4ab2a88c5f90bfe13e2a87c5110af2139c2e6550d816602b4012550b842600d48f553b78df64eda95dc549257536a615e86591b5154261de842507a5541e19f838aaa0b0a9417a5503895a1e2aa80c7b529ff1e7c06654fd8c7a416a997c3d507a60e74997547585c251d2a7dc9c1138a0092882cc89094219ec6f2843b07da029c8824fef894a0b5c89e91391fdd4e0e1719382a9f308442908214a9ef19ac21854f583ca53ce1708248a9e30e741ea54ef80aa03021e0c39707aa17a41e05253a4a61c1295fc1e5257d53b6109829f020e05a40c354a5894610eca5254eb8b3a1c12a74c2130a3a2792a73c085011d539624a85bf0e3d538e99d88bb0f723462a70d1391c39537ea0d818a9a430b543f08d20a9bb0b2c17a54db82d60612a6cc4b101d9535e346824aa9ab458c06d4533875614ca0d4c2d50bba06a2a69c44f08014dbe3d287a9227220c49b7872ca9a312d494554cf8a961a8aa66c2cd05aa3182a65c74929624e1aa64d41b0309531e16982d5153d530616e94c087830f542f684f90b5e147c1e054c58bd61ceaa61c16b0f5953063a99442a97f0264066549b8a7a526aa5ec67729770fb4692c4a31a4952c62fa94b0a17742ec06854498dee220c6cf84b70a8a5122a5cc6730d6d4dfe166937ea96f02646d254b58a92180aa59c4b30e7e1cf42fa92e2a96317ec9e354af857619742e28718a95b150c2bc54378cd60264a1b54ab86820f4aa54c3ef0d0a194c9f454a78b624f7e9ef84f8a94b0fb469254a388464beaa50c6010369527e6cf92fb0d921dba92ec2d7094a49749c84edb86aa3ba2758cedb1d62089c7614555856a1552a4ec61d07a5526e29f8740a9330cfca4bc4ad079d518ea318ecca7af12b49eb5365856a036c3d79364a89f175ca2754958f7222ec70e44d189661584268873ea927128c16b8de501564972a48d34120b5523e16a933aa91b22b417c8dfaa91707943468248a91315d40b354878b3a31faa42c7ef045d520e335872ea90319ac2eb8728a8ff1fac3cd547d8d1a220aa3dc31b07f551e625091bea2bb) (ReplayFast.packedGroup 6 0x596e06c91810979596622984c2acaf0284167818caca72144452964faaa6500ab22cdfb256a0392b12d1af256a34629a8c2a90b3e4d44a8255f78cb258a2af4c6112b731df442a55758b7e1d1438b55138e8655d2a78d4f105e553d615c875f287953c6aee88028e770b9c39d548b8bf612cc1e7532b8b664caaa32c7491d7510f624d843d097d4db69b1864d26d94f7e9ef83d2a8a30b5468a544b84ae522a0bac2e502e90a663698298a76b0a9ca255395857e56e20f7c1ef2a254c8e2fc945084ff053c13f4877829e21da94ac4ad2769449e02a9394960749d494a41e983a2449c0f484970c42189c31481d5038e2c0c25c82570ed20f4c4379275261e58a4105820d089221bcb14865d264603d43cb84b529e257da991cebd07a60c5443780f50f2e12d417083292c260f54959803b073e5432581c62103aa071c0f4912704d61b7c36487570c52189c24b886f0f2e1124581502b887e25e26bfc2a718b3535417b4b03897203d425a83d5073e0e740bf83d3066658e4a328c591d7a40acac18d7f160612fa815d323054e595417b91df1006127441a962515f20f6c2614c59897203d4069902b01d24f046bf84bf093a126c9e195e918b135fe428885b0f4e201417b96532c9e029c6bf534585a22e42893c30703d3074431081e8a09b1a4c2134f33893a4d1425f421f95c62b1ca498a0883d3071c0ea86290c4e075c24b8605043e1d5c0f44eb1ac3612fa0f4c86f0f2e0f4c25c9275057a58a432e81e92bfa1954987963900fa03d425a83d5073a0e7c0bf92bf1d620d1c82686a301d210aa758d1271e65087e25c876907a64c3c18a833310de1e5cb1c80f5096a0f541ce839f02fe3ac419f834329ea0e4473b8ec32c26087c17092b3237254341939228843f11241e98315096a0f541cf8343067e0e740bf83332c72087ab09c90711f223fcb098912a9eb12e43b484330d8e53d410fc21f058659141539656843f034c95980990182003410f82a12ca65954b2bd1df05ea127424d87fd19a257ac5b4565585960b1c1628b9eaca74f0c25f884f10a220e43d3964f2ca30fb4207564f967e45f463e4eb1897203d41e9930f2bfa593c25c876908661b1c22f841d1a5e4acc1618eb12c8e4c8e5718ae1155e2b5456b849d26453ac67589647854e508a926d24d0ff93ac67588851097e130c24e96469d631e9c70b8d7f18f201847585645a78612fc42887a72c89593e2248f32ac9b0b2ca82564b9dc60d9c77d564988a610fc5b25647990e0f6c63d5645a896036ab0ac4b507a935fe6bf8c28a8970ac4b0a5297886a2682826c4ad057a0f4c43791f5068e12341ce9169289507a618a8341252e0e440f4904cac8745f4597504da09a0842b20c49d093e126c54b563f89020f42b1ed16f109558ee1648d18912f0b2444b56398902122c1ea5637895a10a2b1ac055069958ce3d884c0ac63153c27c54219116508419841e9820a07a29efd1f5069907a614981e927bd58be0a8814b20e958b601c832aa94f13e40bc94a6a7ff1c2445282cb27fd5826b038ee32c123beab15c4dd069958a615e871eabef0e44a5595f70661344668884c0a68b4d144275627893a4d9a581c49d09362c0ab12cc7b16aa310caf38caeac470a2c1408212ac434d240a182e101664acaa25c2bd28961c7ab0fc49d05964782b0ec4c32c37477417b561991160e2ab0bc48109160f3ab0ac2b5168d584e1659162ac230dbc86652bf81a64afab07c0390789583670b8850ac1712742605607ac0e435c1ab90eaac130d54775560786c60dbc863560598ee309c9e28c7aac070aa4a6e56018a3a174aaffd339078957f64ce8329207e147c10b55fb8a26145c10955f985964d5aaf4c2f7058a200c41a84bf093633448b18b68807300e4af455f7801e0044afac2bd278e1c7a68ac49d1a2957ce0479518a5e74bcc35d55f185a60632af7c0ff0202059aaf6d2a712f155168be8a1ca66707941718246a6630b4c55d512788a610fc2288cb2a11f0aec99944978bde12cc9458496a0d3423c84e4d7f965e30cc15991268ea7320c8be8b44892f125c2f78d7f20d1125e2f784b90e8a125c3a9874b0c52071c0e895ed09660f541ce839f02fe0f4c1a19275067e1234998839101ea0ef4aa2935f018200341985545877a1be405695ef06621394aa255ef801e0c9c97155eda5f603d2af5c7a722f9561687290f706c63bca6a9cd5300994c7628d8328a4cf0b8c34b9584a0d312e43a980f4a06f0ec45a547b18f6203920c6c49f031a0392815c2052639409e37c81e524cd3b0e8159027029a054476150279d72053c813502ba06e41a40a58ed49d7b57ac75e814d02a23b1a75ecebd029e40aaaf5d0551df6052c83d55e9857600dc43a55e7858a458a8ecc51723b1578e15282a912614c8e1ed93229e67578c79955e5a27a479210fd169043e0a7a8a8d15105ed4d5e1549356abc7419c769814f2145578635482a922c146b62d391c4a123111c2228c769e67419c8538f332132428c84885352359577e10a86312829577641a84c2a9f3114c35c5415a9f25052206c49b0819006e21f84531919004e009801aabb746bcaecd2b5254d038e16980e2a2c745f48b19504aabf557c9bc55758ac212ccaba85b323a5575e89b91bea6d3129489e91390fc2039439781a701324da2aeac2cb0592))))) (q (q (q (ReplayFast.packedGroup 6 0x390c07d90531c7d03ee295862d0a020c2c2c18607026619a443388650e4a1c8c439885d110e16ac2d480fb01fa1a041d387010fa1358eadd8e1b053a38e46ac8e412c6216ec6fc85010d62358c26e8d771c7e481c0994d77853a38e428086b11aee481e4339187299d35de29786fd0df2157c30281bb0c05358e08a92071aed356637d86f70a42358c6ec45bbab76386c14e8e391c161ac46ac96011c7a58fc2dd8e40ac7f58fc6ec56018dfa1bdcb00563fac6237e437b83b12c7e3384b3e86df1c8d59f6b3e8df8ac7f37e42808031230e219c0998e3f0762391cb1f86df2cfb0fdc71b563f96b6167c3108cdaac631abc35a8e431bb24b0c71b45bb822a16ec6ec55df8dbe1d9a8bbc52d0a0245daadece0b112156ee1999569891658faa8ac3af07c9224637e86f70a3a065c2e9404b809622426aac3af1aa9533e0188d58a7a30c243b3403180625a1a99ac3ed2602416a969c5712715205636f88148d471bec37c854d04761a8a904c6fd0df206c4a5a5207806a4b4a710c3090ed537d673586af1d011ac61a78e21133a1ac46fa835d06ae37e26facd3106a2349a358c34f1c4226743588d2d1bea0da470d4e21869e4ce4705c48b08f20f0a6ffcdff1c1638841a88e369c170d941a98e1a9bff37d46fc83591bfd1ac690486b1053a0d3c70593391c0535b608a848b08f235b41e34e0b8d620d3c1ba93349aa31ab437d86f91bfe35449038e0e9aa31ab43578dd51aa2382a2d5c5830c0e16aa99ad3391bf14826358834f2d011ac690486b1053b03fc28b829ca6331bec37c854b2d051ac63588d38a4130dbc904527d805a49f20abc6fd0df60c54b18411582ae04520afc6fb0df21534350411582be0452983c03526314b0e37d86f90d9e481a941d30710d148ee37d86f9299d354637d86f71aa1488e69883711a6948261b38d30a40f152c20d86a0a38f1bec37b820b2b75358e10586669aa3082cade4815860e48ea358c3691c7114ee37d86f90d421a8c201821d065d14163388e82865f1414913429d8dfa1bec18a9568848f0d8c02292c2841f0c5490441159a4636dc08a8dd5238e083c6eb85410a8e377c6f386b1238e151c6f385411bbe091c43287c7102a358a123d1c70a82377cb3e8246841f083c0b08dde841f348c6db804306c6083c9618247a3ae378ca8a86271bdd04566db81151bae05846ef85011a460d5c29d804302920cbc107c6052a2a378c3068dd8822b1bf437d80ff062a04546ef85172ad104566db80ff022a348c021820f1bd614e418a814906de091c2a38de7053a4694358c6050c0e54546f1429d86de00b40219334848f14e4691802d02921bf437d80ff09f2147408b8de31aa2219c8c3927d1bb1083e18a81490dfa122c37d829d090211e437c8879084a152c904834f0d561a8427d856f043a1ab409a8dde822b052437d82910df20a5c12381611a4636dc6ef8d870a5e1ac46f59223022a3754903820f1bae152c06386ab0836376a903c5010df61be48d285650c0a1ab4a8a887f2d12378a107c52f008621943e391f7240e413a08acd2302c2377c91180430dfa122c14e848108f203fc18985232412375c96191c70a8a379c24080ff062611e437e848b053a148c9048dd71a4605846ef92230a5e052437d86f727a237a41078115032e56f46f186ad25054f4627f80951bb1083e73982890dee0a5c10780c71bb61b04aef522386de0d8c6ea8dd70a96471a358cd231b6e361c0b08ddf029249cc3e388650d62488c1a7836f26723752911c0c51bd2083c6b946b182c2377c6db81491b0e49cc3e388650a5e348c0cb86b11bc60dd49114d518df61bdc280836f0aca031435695bd1bd11ac60b08ddf1b6e05246c392730f92461c69181971bc635449e88dd52cfa13f46db8d8724e61f1c432866b0a5e1ac42b196852d13181c6f353d1805213f49e85687876247eaa8ac6fd0dee5452b42c547238e37e2a8ac1972a295a0e20d86aaad034ce469346b19b6e361c6eb86b11bd539d60328e74acff1acc6f5567d869e4ce2b3dcdd700a236dab3cc6b31bb5471e37e86fb01fe0c4c29184f887d30eac28391c707d1360e1ef859d1b0559de2978564aceb18242c181830b551dce2978772ace70b2415181dd05de038c3fd566f9b4247744405663a9fe036a9b9c5dd239548c6164849f23c1425e15e849326e540ee6fd8f6fa30244da40cc0a12a0247923c8c791103243c41ae90fc90330d841b990e88f233c0477c83591de11cd639a90e921960d9487847358e6a40ec86e473586660d64b37407180e21b3436286cb215a0d3c76e8361212e21e4b3940718d9a1b1476e86cb0d8a1b3485696732cc61b343628071212e0e0443c40718d8a1b3439a807120dd1cd60ad842280e3598c36686c5246201c440c873480e31e447b790a100e23ce2097c02b025d01c6014932500ca05240a5903d1cee35b40c090bd075e01c2b39c0c72011598e36286cd212a1b2c85686bf2cc5489e29d9226ace30d941ac90caacdf43541a990e8a0770d4487e5031a07640c41fb9034acdb052c76e566b89465912b34c2a9284544de21a8d429db344dc9b34ecf9d9e0fdc76c5667893e13048e48e1caccb1b1436586bf0d9a145485690952cc70fdc860566188fa133ab2fced72072052c8354d11893a3442b2ec8a70d264ac255cc5a11571) (ReplayFast.packedGroup 6 0x38b4718848e8e6b0c54189893b1bba1cd249dc315062637fa39ac3150626343c39a492f862a0c5c1898319125e1cd426584c71bfe3774247492f8626133426284c91c2a38448af401f8e02007c35ac6b5062a0c4c497401f8e020d3c27584e3062a24ec00f836906a20d9c4e58ef112e23bb24e5c93b0e02007c1a88369062a3baa00fc93b1396007a4ecc36f1db5007e380802300320044189801f063a53ec1e285910ff1272eb0684c292770c4c49d90d5062a43148668701069e13ac2718ee106c625c4867493b8e020c54189893b139643244eac3751dbd272e49d8313062a1c0486389cb219524ee380831306ba3b9c380835b06ba0c4c77287011276272e1a784eb09c625c636d86290aed24ee1ae83131dc524be40a8edf06b23b8240ac36506a63ba235ac36d0d691fe649d8dfa8fa358f48be47258ff2500a380c725102a1c043e880230022023c7ea47d1925e25c439287d1062a008c008831326ca27a40478fdd0db60e2a4b8c72512e226f626684c509923914723915e92e31c944de89cb1c6e38cc4b890fc93971c0440a49bd902a1c9438084cb21f925c6263915e925f2054392892f0e02130a497c971125e0c4cb294971902a25c442887a7114a453c1d8940292e31c943e883150626355246fc3150632237c9f888f6925f1c94b068d510982126418a831909861304219849b093a26f49f889d0902b205439289d90fa20ad418a831306324354862892f1a7a43341c386c521a610148c289d4925f1c9440a87d1125e5834260492f862a0c6424c849f0936127469388df11ee116c9f848158e4a27644b8892f229e1e9c4288815098124be18a87250626435415a8af9125e272c1e292eb0b22175c30c914113e924be57c872513b225c40378d45125e07444fa4d55898610cc1c44af98e4a276457c89709aa359644e54d45856a360c94d859d08d61fe257cd305115a20d4b2c49d9862643546fc8df71a1d25c639289e90dfe138c27a83130cbe190c86847258fa21c9415a8af912e2276469ec43308b6117469e89d49a4f0c5418b84b507a1276657c89711a4e10cc15a936513b234f61f680db1a6b1ea441883fa9a4f115c693497195f2385c42884331a591c964b887d115f210cc15a83131c2e21443928d2d138a036c3d788af2c9d34b640a84be8e4b2be422e872526ca272a693d36513d11c9624887249a1f131c265915e95f30c4c18a83889357114c21f89d8934b0ad44d0c7a7114a2246a35914e8fa322444d287d1062a0c644d5960d0986130424c849b093a26844dc84270d16114c4d749ab93560ad418987a7114a453ca01946b0b220f144cd49ab9122269418a831710a244dc4d084ad07a125c61d683ab0aa924ee8b79402924317bc1e74891856a03cc078897111ae221e1648873a4e237ea405c63d28391f4640584330fa2266c40a82b50dfe13c427188731356172c2ce8d83253601344d288a3115a0be48be8921112226e42648886912344e4a3c81bb127521ce405840308661f444cd88150de2008c008831310e60fb404784631bf61d8c3d28fcf255e3f72443c6f90956457a439c4330fa2266c40a89a5097e21cc428480b88661f444cd8815056a268440589a5097e360c42889ab10e71e9c8be81d11241205624c880d862a0c5c1e8480b88b24d944d747d18fa2126418a86628fa30c4c3928491134a594c25f4725862e0c4c1e1470187ee507235ac31506260dcc1b090c48d630dd4280802d23f64864334468189ba139c2e74669807e0dd403145bb8a06158a283c065238500c628380308b570d4440585328b53161cabd85ca8abf157c5838cfb0ab632e22afc55f160a155c574455f8ab2157465b454ba312124c07a429d8a96218207dd6792cfe396202cc0fb00b10456266881481f735b44454059822a55a402c80570b75016602c9569053a16a407d86b10abe380c0168507075647ec406882b1bbe1bdc37c83e307ca12e43028e6b060a1daa2afc0590b5203ec358860d0abe36e4297814f0086475c43287c725ce355410e9569053a382c35881150df22b9457c839108664c646a88e0f15ea19ec22d8af08abf03ec02c860d2ad216a4358927d230e219c8eb8db7238e37342af924b07ee1abc6df92c31b9d157e2958dcf258616aa02cc0fb00b256f470383ad1ab9016670580591122381a02cd569053a382c02c88911cc501662d4802d2ad20a7407d86690722382c08a86f90a0247c440491870f8e219c2af8af92b7a14042af95690b521ac43408dc70a5e010cb3b92e7043a19cc98c80588d0314042af95690d6203fc0ab85211ce2031402c92c31bc5157eab485a901f6382c3588115029e22446f18dc7238e4b0c02b90531ce20164737852b0d5e182c2af4669aad20a742d48e0b0d6204542458ae51122398c0a78dc70a9e015c82993de8b5316a4add829d1a5916a6add8d2d1c1616a44488d3c8b77414cb1c45ab9b9a0fdc6df45a98b520c5407d86b1022a1bf437d80ff1a723504693860d0a8e0eac27c85211a8a16ac2dd9283249516ee69c852f1a3e015c82945ab8d5e1ad46a48d352586348a2d4c0fb0d6234e46938d0f22ce203441586092a2904ce36e857881fb1ad46f440fb9c1603ec4488e3c81f73764add8e1b053a38e46ac8e412c6216ec0c08df90d6204543778d631b7a4ac402b821d0476)) (q (ReplayFast.packedGroup 6 0x391a693c3711c8d21fe6a688791b2237bc96180c71cbd21669898d84867b151437d86f910fe1aac201833d06be01c4735454386ca391a1e4c01100b236cc37e86fb1a9a05440a58e6b1ba604042a1885909f2145470a8e4706d20a6e70a8e7900b236cc14d848b051211e46af819b0792060c81b4afb85260a141084af98ba2146c1e14a018dee1be436d876693f31bdc37c95de93bf04240c449d5889210ec57d49b5889226d24e8c00d24bd26e64dc89d11e7e0eac79d49d1875e0ec486649b9a1f23d1c1d690d8936b10ec64445bd81ee143c01985bc935719c49b3499b83ca3fba4cbc757287925466d08921a3ba23aa47bc6931c1523c6255873891d70a9ca6e48db896e1ad246bc45328a10e8e16c83a29187094c8dc480d893a46fa3afc45312d11c0616a9372897712ec8d546b58e9240ca30ec75b10d50e8e1299326870f0b5c68c4319a8c6052c0a89082862b3be40a5907880230c5400883d2862f0d6c4ea431387da4db200fc3ed07461fd2008c01f15f2004200fc3170632007c18985d723960b5c16a80ef11e10c5e00f8313093a2034260401f9a4e0c4c00f85d7062e0e1c4cd88db0d6a0b5c2f9c4331e650e1e18c83170be60c4c24e85d7062a0f6c46b931527223ccc45d84330f72039404c9469252d0c5e18983190bae17cc18b88c305aa3ccc21992d308a623aa18bc3130632175c18a831705ae0f442568f3308664b4c4d543559e260eb47c5431386320c4c49089b50c3a265a189c355063224844da89970be6349c4a888f705a60c4c30b8315113e4e6c38043139a4e23dc18a831706260e1c219818d01460f4425689de86ab0c6449089b9003e27441ed83548c3b1d7c380435586320c5418983550c3a358c86a49b58632248400f89d1136a27e41ed89b90c3e0c54189838708663ac24fcc9b52c3613024dac3191242127c69388f6901b0c642eb884f227220324d7c2d1239525a66ae91ae921b1124b2d401f8632243400f83191242175c380849d2396130449cc26f1c49007e189801f078923c62f988c291a356fc9c8480d8e5a0b2c16a85f31271007e69383190c2e186448689210bae0c54189801f140223c416b8f33086659c49c589b4803f12e400f44f5a18242dc35790c28633380c18c44f18e921362205d5e909850c6618c8315062e0c4c44f83c286330c5418b921b0816004469383190866175c4b4870109d70b5c79944e3a7764ee2205c4f109d620342548011095a126423986031a4e0c642eb840b01ea1d6c230440b886613c427188d109ea26bc15f85cf08161c5a4d7c4330e36102e360840a91a313c4271939b0372173a27ac4eb09ea1a84205c315097e213c89e913911a227e44e8840b07be43a2468cf3327222342205c9f9132e274447b89df22660f7c205910891bf0af49b848d185962342417c2b128351c063808a008633349c18a83130712175c46f8af900221ad446b89af093e38cc427913906324e44169882e9c672be40088d2d88a612fa18cd139227a2be40088315062e0c6424f80e527220264b1b83d1096634644ef48df8bae2be40088d2711be380c18a831707a212b4696884f10a244f489c87a71c6623dc716872c9c674e444ef8d191c5b09bc06d4e1b892a1732696c4491a593846154929a9c1f0a8c4404e0b84b64e9a703c2ad2cc5380e259880c9bef0a9c9184df19be21ff26bbc743284d0d5618a83131aee4ef41aa8ddd86c63b82365c6db0d96220a6bbc315062643144ec90e69ae342ec06d4d3d887e028c0c649f5892e510a4f9d5eb10a127b617493ae93d312f44f0d181235d271616996249307029cb3149698e0223c2490c315062e12cc490495d8966180c1e94945857e170438c4929857e4cb2486c4951a7923968d7934107f90346226806101a10726068879f0ffe0bca0c9c0bb086104a6b1d80a32a01008e3359326802300444c182f70ffa1e9c0089135130500663a4952280230c0c011894509e213ac27184f511ca27b40eb89e103261d243ad89f30c0627a42ee8011039224342bc85592161004627181d711ca27b40c9875b0032257400889290252074c4f484f509c613ac27889e1121a15e408495b491cb1bfc4fa40238046064e00c95228047006427884eb09c6008c00884f5037e24341838df70e0227a44f6875f13c215e42ac808d1f75006600c81d31219006600c825f0292008c008808f1bee27d432c886b1ace085a00cc0230022023c1818149004600640c9896901de239405d80a11f11064e6b883131f6635cc15b84e3002213d40f282d91aee3c24a0a82112a32064c6ee8f171f7a0ec44e24125824a085a6ffc659057a08526fcc1e505c6535a6fbc75b13e9377618b83130b9245ea6dfc2af22c24d8a6dcd0d507623d0a6bbc1e504a608526b6c2a91101358e87483571df135768c084c29ab30b547994d55859634526a8c449097d237e24c849d093e126c46f4d4585c6512a25dd1c9097534f618b83132751343e24984ab0e8e133a57cc315062e486a4fac70113d9272e24989bd894e133a4b8d5dd115924eeb03836106ee0db4864492f895e123a1a9c35306be3b9235ac6b5062a0c4c4978ee31dd60d44779492f862a0c4c497835d06d2431a497c315062643341ab90e48e6b127c16796328e031c0400f892f062a0c5c18c8735137a133426284c906a2) (q (ReplayFast.packedGroup 6 0x158c06b9676828b06840b78247009e057404a8051022a0cbc09a80c5008a14bc07c87bf028a21720d0c04f02ba02540288115048e0cbc09a80c5008a088437b86f9120a26dc4d98673135a09849bb895682df013c0ae809500a20454123832f026a03140228221044a14bc37786f70df218b433786790aca33146638aef10ca1b4c13187c71cf631ec19d81a10552480c1784145809e057404a8051022a091c1978135018a011411082250dde1bdc37c8145198e2bbc1828c7b05520bc43fd816f16aa06dc5db81730fe105be0b787f0828b14bc02c86ef0ce61594432886d0f8e093c19d85df02e638fc6d5802b0222213433482ab04fd011610e813500b21bdc37c8d951b7a372c07b85030056182c0a28529060a16ec001804510ce21a46dd87bf10560d8c4268dcf03020cf442e85831b8e189c2e8920f0ed50cf637c862d0cde19e46e686d3198904d602c814f02a23652062c32f048e0454027809502ba014402c86f70df203146d58dcb060a140c2978043026a4b9c35687c70ece219430285ba818b0cbc1238115009e016437b86f90a520cf402180c525ce0f243e380411b5e2194182860b0d92475c3b386271b4d0cf61238529065e04540ae804f00b21bf424584790dee36546de802b0c1616ec43387bf109a06046a7810f067a371a0a2c0591b2a00ac294860b0289031629480590df2010c97387c710ca03141e480411b5a182c14c91d71b4d0f2629492e70f8e219437b86f90a0616ec09a80d78c0a1ab406b432f848e0454027809502ba014402c8d311a3e350468d860b0a0605341978d1286c71b2491d433d8c4e2be42e6432f834601243b94247812a34e404a804f02ba014473280591b46370c0a5811500564c7c6b24115809e025408a82468643538c3fe40518dee1be418286210ece27e435686d30d92014214dc0590a0613fc6d64051891612041e880590dfa1be42a38603033a091c028829b1a92346c6898d1f0a56140c024814d085d0a6e14d850300560544197886506421f1c19d8dbc865f59dc2b2852b1b9d0c86432886d0f8e093c19d86691ac10a6e02c8d951b5a36bc0a7833b242e0312028c0591b46370c7338d650a72012469c814b00a1091e1238e391c9a0dcc69c4247a4460dd41bb8e3682bb013cb1c86212411025602786dd02ca4702028d317025d013e1e4829b1c62013c6a6835d1c8d013e0278e6b053638c46f786f900a2100c12380951ba605740af8aef0a0a2baa04acdef009e39ac0b28094848f1b343708e83080a397a04ac011009e39ac1238e7d0a7a0144201829b1c6237bc02c8db30dfa1bec37b86f912062bb4577926b09f23a0427d85151c2a02543e4904f043a19ec3558e82848f0a6c2eb961680a30a6cb0b801100a2013c735829b1c6237bc02c8db30dfa1bec24086f7090e14f40b2890315da49ac27c8e8109f6145470a80951026489c6e98f2308625994351409580661efc326811080a3013c7358def02ca2b9a027c29b1c6201646d98503009e397c1af80511d0610143598409066d014602c8db3080e014473e829b1c62013c72f8def048e1a8c6e9829b1c62014473e80591b66140c04a424786be14b402c8db30a061ab42b2886523ee0c846b54051853638c40278e5f06be14b46f780591b661bec24086f9090e01446e98549048e226411d86c30d563534740840302a24f6c93d8862848f004437d86fd053638c40278e5f00a2374c90f835f0aa637bc24086f7090e3a0c21384050d6632d465986e30cb618f45fd917103ba0f2461c825b15cd01461af80591b66140c0a68051048e3a0c9ec927b2531091e02880591b6605341af852d0a06151429d86ad2cee04d4432821d23ee0cf2027cd4d1bde013c36786a31ba6102414d8e3100b236cc28183630a76151473e8095812a391a027c409053638c402c8db31d063534015804506c6091c6c89211009d091e14d8e311a9a0d8c02c8db300563a0c204852d0a06154c18680f70dee1be42a18dd3048e49443568df5102e087432f904f065e39e43e487cd0ce219b43df84db198e16644264817853638c41b180591b6600ac29685030df2216443f8677102e4f6c8fc91f290ff0cbc3388c42902f06042a98df50d5a0d8c02c8db3005614b4281830d01ee1bdc33b866f27b6204c40b87bf10ba21b408885990b7607cc73c86052335216637b86f9198e19cc620465f8df61bdc28c865e8a8701646d98503053638c46f786f9047205641b1852d15de2b2433d867325024f6a204c0591b66101e0a88d4c85370f2414d84091cbe122c23c8d85080e146c1e3903e8537150c6af8e471c2a01646d986fd091611e437b83ad05360f0c6e48ae50302075457c85d28a8738546a683691c8d10262048e150a86004420488591cd6150437e86fb10fe368427c487f9c2a144c1fb8e8090b338546f786fb0dee0dac1fb8e811b0a0834ad7829a8813358c2a08e6b1a4e21fc6b1854f0a82382c7418e6b0d66374c219848105220a5c2438d9108560944204822718aa21643714d63886621fc74180591b6612042438d631cd6140c70193d910ca1f1c7198d91085649cc4538dd29c6721fc6b18e031c17353402c8db31d0639ac28193d910ce1efc015811103e64f746c24e039ac6349c7354d6380221bf437d851509f2358c6d0cdef02ca240a6b1cd4d06e6) (ReplayFast.packedGroup 6 0x234a44cc899114e3f441b48fc6914f0d5c1ae8fc891333a8c75083511d4921fe3ac862290ef0fac1fd48698eb2454a433c44d1ae12196af6896090c738143d948599bde45a239fc8052b45163e3b69188836b0b7c0da42858b5a216439f847308fe4624142858e90b30a04146918908ee163a426c2312379205e34c866c8be317c43a04815889254da409c055113d0d4e49d9609102a0d4c76f4809895a0cfc33147f7a9fe37ea3f6c43929791f36a0080e48f8f1bc43f247b1858e458a0bec17d26551b3616582c718ce1b345cc477388960c74200471da8d20f4c04c85d724b91bd607d873c8da31a6434a80c48d9b03c462d80ef077a30bc04c82a70d9a03743d38851226e314c3688c630ddf114cb3146cd83761b3459a46d38ffa0bda368d1970e8635ba366c06f2a563122361c6012a123d92359c4a9085611d42674563a0b6158c68c46a3867e58da350c44f2cc519e6153866fa9aa23aa336c4af0e711986165865f854655f2311c493258d181ea8080e48b771d1c2d8c2bd0e3516be25584930e7a03ec39f4565814652922b1c8310f69150e2fd85f5018902561b480948a771c6c239847b0e7a45a4116452da2b24612295c02d06d2010c9e74529857e56649ca91890b6a031207dc5452312161c07d45058d1a36c2281c5870a8e031227fc2a91aad13f625284bc89f3228c26dd40309a316446c744bd85ae44e439685d722a9122e1f6849b081d11be24f87b1097910be259839d0bea0f52204c6a7204e1a82203c51f0e3d0046008908e880b0044a5343cf802257d21e5c01128610f26008951287830044a8643638022562219ec0112b290cee00892de866f004493c432f8022544214ec01125e90a6e00894b0853300441e0429780224cba144c011243909fe00884d084c70044a65424f802252ca03fc01100fd091e00887f684630044971422d80220f2a112c0111bc1088600885b0836f004491441a1802211ba0b1c0112791057e00885ae82bb00449e3415780224d1a09ac011245904be008871c81f700448e840c5802213e2012c0110049012e0b191d8806307540e381d10c0a43ec01891110c4a443402580c520ae39dc86d8eff1e920d9c0a7907d214e4c3c04b8d5b21de446488b86af22ed012e77f910d21f63dec0258f4881af010c43b805080970dd499287870f0a093c8c391f710da459c02590db21de39dc987905720fa14bc2dd4031a1f607540e88f7b01ae3bfc018905700563d241d7806501f50456257868b0e7100c673b90db1e920da40189219264903f601780fb83061e3c08740d783aa071c0e880d7221a18a488d40d7a1f6031482b8e7721b63bfc1b3814f24fa41f4404930f23ee012c87740c582a23bfa027c257237100ce019804f0916120437b86f9008a18841ea4045899a3882019c0c5008a1bf406b81010066045407d80fd053a04ba08ac115029200cc06b80c50aa6011409a81570dd25974ab441578022040437e848b0df6120428f8157243e0f3a09ac033008a016437d82890dee0a5c09a851f2626084433041358066011409a8059052e0a241098d73006e1bdc66186f9198a035c2408291090e48f49598a7d02ba057c736816f8f4a37ea0aec291026a120437c8cc5008a0a5c243842b049632cca498c3e822b00cc02280d7020204540ab851f00b20a5c144821302ba35cc01b8487114e120491e842a82bb011408a815d10f2361c0638d22822b011408a8011018a140c02280d7025e04d437d86fd020200cc0b7851f09f215340ae8deb1bae101419b416f80b20a5c14480450426031428180d7025e057401981351bae35cc2969251006e21948fb9263247a361a0aec0451bb500ce0228ddb018a011401981151baa375c0ae81511a4505761188d22825f1bec24086f9090e1ab444c80fa8067011402c8d9901ae04040ab8135018a011402784fb1baa348c0198151025e057431386211bc637646f383ab0a524c0a0aec033025e13ec37b8cbf2412379c29483f7234a4c0c6f488670a321efc6f185a71ba104be30292091bce181c1fb8de30a3237a206bc0c5008a04bc06b40fd81fa376a06bc04f061203142a9804500b2059c37c80d715de1bdc5768289052e2b540ae8ac1042618f4afc415d818a154c022805902ce1be406b8aef05961bdc6df8aec828b563c45640d780b2035c6cc4135808a0314097cddb06e2376206bc14d1b6d03160228d23018a013c31480d70612280206bc04500b23664062804f008a04bc0ad8149026a05140ae8ddb0a8200ac3148de91b6e010c06b878700c5035e008850d0dfa1bec37b87bf07ee47cc6ea81810a2a035c27c8de3134e167c4d8415d8056375c6db967b25450516062804f0c521bdc37c86d127a104d60228ddb06e63762097c62923b615fc3688ddb1bd20fdc6b98dd5006e455a08ac0591b31035e28886230b9903160228dde812b1bd490c933680a3010c0974045809e016437c8247008a140c27e829b0532369a022c32f009e057404a8051022a091c09a80c5008a087402c86ef028a035c43388650f7e1f1c8fb833b059a0c1c0b78daf0056044442681f303ba538c3f68267045a031c36f8e5882df016437c86c906c61a9420192271b3600ac89640d78a5e1bdc37c80d6828b091c027815d012a014408a832f026a0314022852f0dee1be40a2886701af)))) (q (q (ReplayFast.packedGroup 6 0x4c246f78deb029637a494e906e9283245c8b1893c924b24740378972803b1884437862703ae07443cb801d0eba1da66bf891d131a1f444b9453389e613b427284f712fe24944e087b11281007600e831583ae03d200ecde303ae07440ea810101fe034c25a8cc501e20c5431086292c724a2c7618533003a0b046db8264803b1d2c27984ed09ca13dc0f4825712fe007449245338ed254c413543159bc6232425a81d5038e1394080800f01fe0c6430f83d32516377c9848def062a37ac6f4929d2cbe425457c83690a6537be08080ff1ed240bc46e81a3127937ae07f81010632187c6ef88c903a2071c18a8deb1ba6238448b4deb82960dcc843853320e137a608080ff1bcf41fc82c814b1e0133166f184e50202003c01084f701fe232466283190c3e21bc38b9189057a023433286d71f89331637b81d703aa040408180ff0c521d5c6628ec29bc7378c0ea81d711fe074447c81c711f61ec4ab389069bc707540eb88ff038e23ec16396691221378684390791e5a060c1d789229bbf040407f908920c6052c7864ddb8566212c2d3931a91c33a440c18f0a91bb010479383af20c1232608080ff0c4e189418cc31928c640bc0a7905c836b0e5c8aa81b523ea238446488dd0cf6589a6ecc10102060b9ca50485986120c0c6f688589baf44c405094129bab1be417191689ba7040407f94631d9a3a6c30f81a31e192be608080ff15f23b0a23cc47908f645a26e8c5ef287d372e89c913d094a372c072485986120bec17f88589b9f0aec8134dcd813253da6e5d3551c39347e0478d1e9b931d6c15c833a9b8f125438f4dc3a6924e7439c4dbf8ec626f26dec6712676110cad54dbb8eb2496a121c119079508fe121823f053d001e0238065000d14ce1d585330c1249da6dbc2e122d136d637380710dd936ce28985110e2d00360068009018108ce11c82330115058629e851702c24b323e0c3af0a12043c3e096749b5f0b249a84dad893a547a6d5cf6f235d369e1e08da49b470cfc04c94689b430a9c8ef4d95895e1a2c3a182e70e790cde12b83369a4325646ca447f88fe3482245c43509151fb616787ec935712744d549d986ce27624b6c2bf12d90a163a282848c2f185c8ba45f185ce17c2461c2d91185366e12b8df88a0b1d342824d9985aa4da20fac2ab03e9067e166819e84570b34115433785be0cda6cac0d328910a5e25682969b234c74b164d878a925882202c289080936160cb95fe9ae70b34ae94d6b85464f2a6b2c2cf28e50d8e17183629ac701649854d6185665092123c257048d357e15f9592849f0b8c1274d5b895e1b4439e4d4f895e353615c82dd0deb1d2437a86b49a931d14a1e4d4785ba1d3c9d74d4185924cc22d7c7470b5d34e637b95969a6356e47304193895a064a693c2a728211e3e017878f23e5064e00b8021067e526424281929a47143c295413389da1394099496d820603fc4b64d21890a0f34213486590ca233268fc10501fe4af268dc45723d914b619f852c9a2709ac7614cc78e2e462415e8664998b09b413582bd257d253e16582c7129d32d64c289370bba264a633c2bd04cd262684b8092836b040408181b492db17240cd47378502040c07f87370335246647f890f117e242c65a89068e6f13cc27681b307a6319c2c881bb03960bf4161873705c635fc48c4961894a45148df4919926e23fc4c288cd132612942ee91bf117222ec3be87b90c1e156c4b6833f12311cde27984ed09ca0404175873707aa0e5c2e587430e8e15e4663893711fe26144b0897f12e633144c44cc789da13942bc810101fe09ac17b8ec30ff622fc47e890b227a351a662c3df025a156483a4cb587be37da633c1bb039613cc27681b305fa0b0c17082e9096a03c41ea839718ce591c49b4c678202591c47f898512c2264c4bf897307be04b42ee90768f6f1edc9c8480b98ce202c15b891c99671d349d74c678576202a439c2c710e5221e153888698c71ebc6fd4c43a7a637ea620d151100d1b0636786c1042d30fe1f688e49017041407f880a9873036ca7087a497f712ac9d24af98c523b72577cdbf04ee4dda573c49f23c9269e162964692f3114c9e2495981a6269a3f6c0a10fd924d60509662923334644bc443d923224d4573843d12b124d6428885b0f4e201417982c7235e24d2573c2e10202041405b8db492b3566c4ac4ae5892a55d2564c49f1a592b0605086a0940319aca7c491985460a9448c49f9893a1cb200ec00f002e008400e957922c653ea4fbc6f302d6177469049cd8d6e4cfc17b49b1889e24b24d3c6f905d245a24cfc0eb0cc5260e99488b48f5b1eb4894495783ba530a405c80b042524c64ab893112561674491495f8e5a1824260495792ae27dc2d089cc92af169c2cf89c692a7040400b8021020a02f4a7980c092770c7486748c58952231226dc8a509b524162f78d1c91e71d344f648ed8cf6452a469c2c9059623ca462c763099d229e21d898282530b2c6df409381e603c404981290e9a229c4a9867912bd229e15691af2afe1e9c4c688ed0ffa355a094c021001e02340948953118a2266153834da26a0b24938412981260ab48d787a70ffa04a4326898d1aae23b2094c4e509ee024c3338ff2812721fc22c845d086604a400b84ed069a139400792a90042024c44c4129933e03cc078896d0252) (ReplayFast.packedGroup 6 0x35c7bf410f820203fc01f810f1e5a3c9c7a98f4d00561424297860d2481043e01f8065264a1e1492792dd00f103f67a180411eee441c03280fc804301440e584e509e600742e683bf0382074c00b800f00424aa2046c4f309da25743314021804213dc40483f50dee0e5c087808d091e12d407a410f89e613b40698483258a4a2c1bf86031a1e03d2081c4e5001e0d3c95480510396005c049801d09e6139408183c5020b386c8ce410389e6139407f85cf00fe040c8718f7320823cf42848183075e01943c7410381fe0da47608e9111c20eb4491407f9e8601047bb90d5220e019428781831b721e3a028c0170126007427684e5001e01fc028832d0af6240c060d3b909c6440c1b78ef880a3024c00b801d121e01fc060890702020d3c081890b07be41e47a18f771df2014402480650a161e1c3c287bf249e043c03c8611093e34c2081c09301e203cc45f889911fd030648384e5001e03fc0208f27075a0cc4820408d892a0e5c254915313120f441bf938880ff024c03f88fb002e007427984e50182023448891b711fe0bec17f81cf0a65023603f801d002e0232060c7fd1c2e2444046c4d910b2076203fc093038623fc0dd88f9054a005c8cb866f1225005e184808d018212541cb8093003a1e5c03f88ff0382040c03f809311fe030404684950f2e467400e84ed09e606cc14781c1072e005c099407f811a030424a919d0f2e0e5c00e84f309da005c03f81c1020a0a3c0d9813387aa12048aa93df096612d41c0876d05d6096caf7410580fe0704060808d092a1e5c1cb801d02071bdc38891690906034c27984ed07aa180c3a380f480ff030404684950f2e1c444b686f70126007427684e50202040c27b810503b223e46ec82a512260b2c17a87fb026601fcab880d3117d04ce0498dd912260b2c04680c112da23e415282f50ff644e427984ed03660b9416f81b525e223f4a4989088183024c17e80c105fa024c0c981c10265064e17e801d1afe261417e891d131a167ca0182fd115e20140c9898d1292578c9004193915e201417e8193123a46dc48b419389ca13cc00e85cd009a0bf40ec808d0202003c07f82b31b1e0f140c9876f05824aa41309488832722bc40288a3227a0bf4046801d09e613b4272800f1b1e1e5c1e2876b08f225646ea92a9058606cc399819305ea219217ec08d003a13cc27281cf06020bf4299c5cd08f21e5a046c309011910f62ce91c4811b024c04680c1839604ca046c7690cca1d1c6ec801d0126202c29981d90e861cdc07a83bd12b20af404695ef04ce03042d5843d128e1ec449645ab919a2612060c959057a25cc21e89c8811b003c010808d0126007427684e5020203fc0b2857701820f4c39889530a5a21247da8fbd1f4a3edc7cd85ab1f65030627684e50aee003c010808d0e42040400b91ef067e03044a98449043a1cc47ac8fe11fc617947d44665803a024c40586650f8203c4299888911a6261449b8973105e2472469c2a7129e0bd2444c7fb2272234c44489c7139e203449e48d3925624cc4068916911357ac3fe47c181260704b094665803a024c4058665038223fc48388f911a6458a332c01d01261cdc40580f509261f04140871f05d61d640ec84e509ee222433248cd923a20bc49b4889801e008412a8d1e8f8313cc276801d0c06024c40586f70eb222248b482bd123213cc276801d0c06003c04984e50202008407f84cd011a0cc449288cd1f4e3e647d787c11e29233627984ed0c0603fc02488cd1d5a3f3478e8fdb012a3e82466c8cd1969249607f8f591e1e3d540c189b0923313cc276801d0c06024c39b8101001e008448c808d1eba3fb473a8fac923313cc276860302023cac7a78cb51e22233646981a3128122262548dc090171cdc08180ff057e066a39bc4f309ca040c08285cb0b9e073c39b81bb039634e447d890f11fe034c16382a7123222fc3a382f512261fec89c9392890313cc27683d30cc606cc24084b3095222248b441339afe23fa049c01d1382052427984ed0612024c0ec813305ca06cc16f80f522aa202c3ac89311afe263449285549017052427684e5020203fc2bc8d128267052400e89c10612024c0ec8dd91b02040407f88cd1b4a03c43b5876d0dee202c8b481330dbe0af475e82651a5e35fc4bf48cd9afe23324c9c26d1d8523360808103123a23344c982b12ae2570a049ccc5020203fc4e08ec3003a1cdc08181051b0234e418480930ede1b7c75e84ed09ca13dc3b586f90022052407a82651a5e35fc4da4093837600744e087370612360427984ed0952024c9458d8f0c06066491a4cc5837600744e087370612052427984ed09ca15e436e880b256603d425480930e9a33126c0c149020203fc6c081331b2525fe815897e9017052427684e5020203fc761857b0db61b142968952812706040a484ed09ca0404081810501fe36dc6c08ec31a7215e46bf8093101626326dbc14909e613940808103020a03fc0998d931a72172c0cd82bb012609b2662c60325152be6837966d207927060078021011e040407f8eaf1f62052c7d148c98202378200ec9c1003a378c08080ff11920c643cb861f10dd27064e0801d1bc6040407f8f2d1e4e052c74849c183a2071c4e0891700de24f24e0c01d1bc607540e384e50202003c07f88c90632374c30f83d31bbe)) (q (ReplayFast.packedGroup 6 0xc3c37984bd12ea1c4407983b5097a25d437980ff12de0c2c188830d061e03c446784a50fca1fd440d87a522fa247c0e5890100c211341bd471187ba261c07888cf094a1fd43d288a322fa247c99e898f056a224225ec3b501fe03cc4b7830b062203c446784a5097a20b422683fa8803191c20044f989fa13e21dac0ff076a222440543b590860ed43688710876b0ed4424880a8e2320fc40580f1076a03fc424871110f5212607f8491089a2662388c71101fe10cc42484a7099e1d6442c484988660ed407f88490e2221a44ed8441136521264cc84411375143e24988c4876b0ed428780ff109226a2287c50f108622fe3a889048a1f03c441f850f10152226226844f1359143e07f850f10f7113446a483f901603fc22689b6882720fc209486586560ca4004962a90c30ca498e87698a3e1c5a392d30107f5143e25286f306220c3c28743b5913203fc3b483b501fe0c2c186872501e223bc47a88d50596197c463909711d2155c22a886111d50ed61da80ff0ed30f7407888d4876b0a9c185830f0e4a0ed414082c305d223bc249874723121da417a43b58e4a0c2c187886505fe21ec15f8889104e0ed403780f11181222615388050f5e45f4440891a8e4b0c2c187872490f7040c07888c110e74f4c8be486581e223ba430c801103e0de23b4c7fd0b221da2143c28f050e0bfa42cc9b3109311344054471855221ca07fc47101fe2124078867911e9212623880ff01e2212468788ef26ca23a428289a7119520fe41f8802909b10e4405484988e2210e219880a9077191c472480b86160c443e3cd3522691eee92696028f170794a3a447181e611c23c1c21b29a511c607f80f1119d05be18583111a6a37ea07fc16f08e2226424980ff1a1e26543b092c68ed320841d9447181fe05bc24992c702de1d8407f86f508e212943798311061e25ec287d3a311d511c625282d70de6028c238416f8f1605bc3c1850f0ed227746fd87a70ffa465c49f80f3236e25ea3b4c4a306220c3c21d87c70ed105be28786f106220c3c252816e8f1703fc3c1872f894e133c2d7c33f113d11c6188830f08e21eec072450f8f0603fc18583110a1e276c25384cf08ea11dc079898f059244d43d287a9227220c41fd844f13f652648c287370bae19ac4ff84a50e5d143e251843b0b5e143c41d47838f16202c4ff86f3094a210c4ed878313f61d944c7963b0f6a20f421d85ae90871e2c40589ff01fe1bd2420d29f2931202e3c587551132263a3c7c4a32c76110c3da883d0b5d1e2e3c5878f094a21043b2880a90831e2c3c784a511322652405d36513f91f363fd84fe8f830b243e6478f8de20c44187816f8fea05ba3c5c8990e9a1d549b2898a8f070c4418784a308861f943b4c83b0b5d1cde34591848e23129438847338b3a500a392c59d0e491c8618583110c86483435447118de20c441878471100a580a37ac33f0e391b46255874d099d19be188830d0156103c42087bb254d179633b82cf0156349207fc43306160c4407f821b07f5143e25185af10821eec287827b1a3103fe22b845d08660c2c18885e5094a128c4ee89d701fe276c31ac64307f220c4454930481ff18d407f883712f61ebc89a45e5907610cc188830f0b5e275c2f289db0c6a20b441b87f50f5e1bcc4ee80ff226a25ea332c2e305fd18d6219861186160c441fd45e586160c4418786f10c864b9442145af86220c34051840e8b570af432c94548b3712cca2f45438a820f4a299c4532c3914a622c8dbe8a1f0c3c18887e48a1711249b1936d115a11a4284c8351aa1140e309887b272113de3a384930db21b3c38d828104d113ce249871e89db37ec272c4491ab90f3e16e82b9092a0f3a271ced3029640d224bc803106a1fec89c82cb093a257c8e2448381e22a02240c74d11e111e6254878a880b14fc3628576801f003c6e443cf801e1bd21e4c00f1a990f060078d4e877f003c6ad4363801e369a19ec00f10990cee0078502866f003c2a1432f801e1b4207dc00f01f50c06007852885ff003c2d742fd801e101217dc00f079d0a7600786348537003c1e4420f801e083a14cc00f07810a5e00783628513003c19e427f801e0cea131c00f066d093e007832e848f003c14e4231801e0a6a116c00f0531089600782968443003c14441b7801e09fa0dac00f04c506a6007824e8343003c1234193801e08c20b1c00f0459057e007822482bb003c1104157801e06da099c00f034104be0078162821f003c0af4105801e0572081c00f02ad0406007886081ff003c09740c5801e0312012c00f004903f634592fa81af0b546de4095892e1e0a049c6292a9901fe75f807f2102052c781407f82a205347654051a3ca44fc898401d82d606a200bc06f205a45f2007c4f309ca0074049801700a2074c0e581c1001e01fc08285ce80ff040407f83c500fe02544e38973124624f415282c705ea1fec3f080d7210e008483040d782d6166c30481a701ae060c760852b2081035e7938e911a463cf204ac3c501fe23744648021075e0eac79e40219f063c2c7a990e300920252007c4e5001e0084198408d9e7242841d790bc8043040c02881c1002e024c00e84e5001e03fc1d0808d00421e5c6c7886f2552175c1c080d71d823a4474d8f0b11c20194284878e81af03fc07e81d30202043c7b68f691ad2) (q (ReplayFast.packedGroup 6 0x3982185c7b3116a3874a9d827b8cd602641d1416f85b203fe129899a80072224001861102de202c4c5400386f619b417483ff13ea0ffc13d849b02de0c2c4bd80030cda18441bd80ff061a1dbc41f83bc86171c8400188c884f7000c0b783ff06220c3c96a86f104f609d48ef898e81bb0b1432f40038826200c1bd866d096e1be4069816f07fe000c24d897b2ac6261c1bc896f067e19bc4aa82bd01ba25d424a839711aa371c247948b0bea170c1f780c481bb0ffc1ef8848800719b41bd816f07fe0c4418792d5103a000cab1898680070ffc188830f25aa09d425f88510f4e0374427883902de0c341bc896f000620b472e837f1c5d000e0b7837912de19b4185800309aa0c341c18e1f1be60e147118d2b1c321abc2ac91e91c561cc4713438382de0de44b786050cda184418583831bfa135c71a8e4b0c161abc72987311cad0e0e0b783ff06160c44186837f07063804357840d1c1a106c4bd481d900619b40b7830b061a395473f8e291c121d141bf898706f225ba401c63d07fe0c441858803097e214410d83f8900718f4336837b02de0ffc18583110936104c4bd9563130e0de44b7866f07f2255410d823110a2235426183df12e919b60b788270cd918460b788270c2219b620989948c23200c1bd861113da1a2c97d874311c60ad41ff84490cda036a308c3ff103a112430848e382de263c15386012402252a46ec7a5109e228c8a7946b0981200e40188350ffa1e9c1bd881d13da1d0c6fd88c891b3046c93f48c982de104c4c7481d82de0ffc2248d43082625ea1dac2e30d3a21621bdc16f11910de61ff830b061a155c1f0881d06f105be444837b02de0ed21bdc8dd11120dec46e874911120ffc07f8311061a0c3c96a882d1cba38bc1bf84671a8e117a1bdc3ff06f62126261861190a2086c308437b89320f3c42480ef06f6236246ec849104e03bc47a43b590920ed2469c69d0745232607f80f490930ffc24f8889109212fc13a8e24918f0afc26c8329263a147c38c488988920ffa426c4331121209e1ff8311061e1bcc24e844925a90efe2fa83be88fb1a349c1847d104e030c33f85eb0bce04bcab580c4904f07b49f547398dee36a443582bd0cb211d423985b90b5a14ec0b1828b0c761ce42f5812e8cdb1ea44188610897b1a3c34280c488270ffc224880a87ff03fc209898107fe19e44f8441381fe0ffc4f886f301de238c25284bd0cd90ffe07f83ff13a610ec209478f9b863b0a209c0ff08262604185831107f620dc3d795cb0cdb073c493441381fe0ffc4e9866d11c6104c3c789e68cdf0c4441d441381fe104c4f58743118e03fc1ff89d30cda238c251843b0cdd19b607f866d13ce03fc20989eb0e86220c34182e9053606dcab1919713864e544f18943105e249a336c0ff07fe21344e943ff81fe19b420989eb0e9226041ff88d30f030b1cb23469987de4fa2336c3ff095e03fc39e866d05160a0416e82e71302250c34c80ff082627ac38d8475092a18ec4e1871901fe104c4f58591002e249c2e283368d3303fc1ff8ebb12ce19b420989eb0c7a569c118895a87ff03fc34e89670d16279c34a8699082627ac185830f119248dc2fa832f07fe256c15e94af020a22244938719092a0ac42c889c300de0ee496b882687ff0ab40ee86470f020ffa466c1dd2a91232607f84af082627ac35a89810d3a269c4b347e58bce0a123e6c5c50e3d17c634e85f0882703fc3f289810f9a104c4e1952b1191104e3e680ff0826250c9f087d1124d104e3e680ff0fca2604163841313ce516421e89e2882703fc3f28981058e23344e980ff0f9a0ba437f87e50d5a21643358981056a0c4418683bd0886026420982f2919b03fc3e682e90dfe1f943568859119a17bca8447cd81fe1f944c088e305921f34af089e68f9b03fc47187e513021f3425189d32756232623889428f9b03fc3f28981061e0c4437887f50f991f9637880ff06220c3c46e89e71a8e274c07788e309461f943d980ff1a8e274c3a7942711910ffe185831107fd237615a830b0c86036c9a094d291ab0cfca8148d39eca250a42cc4b310b1233e89c8840919b03fc4f18981087a27aa465c8b5108123269538966918f509c4b348c5896204cc07648c19d86074473b4891a78247d2420c33f0e5a1cac2eb866b1081222639880fa90d31a74434946090f717ac40b4869879a10c242cc73d0e8217bc3b7484986220c3c24f92d4908717ac08a481d89862074429483f9106107c21290f09067214c261482d86160c441878e1325a9206e31e888e8e2312cc1e743c989660f2236cc6d90dbe1c6a1dac0ef11dd0dee07f88e307be5304473422f825a08ba07fc0f306f60ed44bd80ff12de10dc185831107f620b441b913d0f5e1c444ca8dfb2b96036c4c7891f04de124c3a38d5f1a32233a388c311061e1bcc25087f48c6b1d1c8cb437b81e60ed41bd845913161c444c784330c691c46388837b076a03fc4b7843306160c4440d83fb106e1ebcae5891f267a13644c383dd12e9206e266837a8e230ed41bd8459131610cc31a898f076a03fc4b7830b06220c341fd8833106e207c3d783792b96155c48f933d130d18d618583110c6912f6188830f2466572a1bdc3b501e60dec4ca83b501fe25bc1858311089a0fec41b87af1bf6343c4c7437b876a03fc079896f0622) (ReplayFast.packedGroup 6 0x2e6a377c2a70ddd1d7e3c080a488531bcc16a816b0f590296419875f17462ebc24e84c110a21e9c5f28ba3175e127426088530f3e21443d3884f227234bc8d78b91125a2e048d58bab0892033404c80a5013a10a23afc75f106627cc4c887a30eae02447ee47a39a5e099c3d190a10866114422989d718ed27ce3af8833196a26443ab89da932327cc4c8917d105e1e9c64f88512c1532d6697875f106627c622487a38986213c42891390f4e1d4c3d18c8713a74f1461447a3a2fa590c8d58b488ebf20cc69787a30ebe274c4f5c7570379274e4e9844912d1274e4f88bf88ebf074465a89eb08a61d7c9e28bf88f4720cc69789d328ba32d41668449098621443d38ce90f46029404e84291323321c3808c80885352a4a2e84b9198a03844c880d900d201b43ba879500f23ddc7ab8429207e31ec18e8f708f47130c42d87a3019933a6261885b0f4652fa662d1cb0bae21bc3e6822493a720cc6978cc51906321c4e98c28998b34bc07081d109721db422484c310a2214c3d3879f196a27ac06693c5014a02744c880d900d201b43ba879500f23dda65acc2f0e0230d25f2d17d16292a0642887a713ff45f48d78b2490670ef404c89ff08921e7c41949ff889203324fec4492cdd27ee22994f0921b01bc48649f396861c045a449f18e022fca4abc2ad12ad27ae64d87011945279e15e865d0e310df62ab831d06f9278e152920093bb0cfc27149db90d652a446f85b9044221ba3d6c2b103ba1eb24ebc33f293a0e3a4e9c4530977127425d49cf906a20724e4cb770b3a2df24b2d4a90cb6031235ec467112110a619f845b095a10a4a0583bd27ae11d435e876b12ca58a24e3d2450675270e36486df0855121e36486df090d27069878dca9377175ca1c49b7856a360a4d9c4af1d76370a04bd30f012e08e421649b18bba35624d6c5dd09d526a623390fc930f0cfc962833f095a50e42d79159130d0efe16e83be925f47945cd406780ce090c0cd41338df224ba057d2b3015e23141cf8132933312bca304515871e0e2428a9204923b0cfc962891c932b2a34b2b8c4e923b1a7c4ca458189c21602434c4ad28c21a7448e83368d3f12b42d783d307a2456421888690d3e261a4cac4ad07a64564943843089c712b41e983d1253e0e742a2922a87ef40c41fb84e302963b3a1fbd06d20ce0fdc832498fa16e3b740a7906e931b137495c498b8a2e15ea041c0d5010526261c783892cca0cc24c3c58b0c05199e92292850cce448437246c788ea24fc9908426890f121c2569185130e00cc14f4487890e561c14f442988621b1c2144987ab0e109c2158349234126165fc88cd186907e60ee81f886d70ddc1b58ee0902f17ec40b498197e6326c4668c2e92ff4d94651497ba122581234acd9f11061a5419b4975898621443d3897512f61c046fd8bac92f737ec64e49759bf6329234cc3d3113e10bc2fd823105f61a6447f49738cb2542c6ff496f8576456a4b6d26123d5046e08d833692cf0ca428f8d9092bf114c671495d88d234b24adc11b0cb615b49fc4959892a0bea4aac4af0e864e0a2f8c4af0be1254e8d78a468aa31d2c4f642fda35e2faa0e6c74313d906f60de84ad12524e544a284750ca20bf4110868f0ace0d1c2a8843100a6073405b813e929f44e44a5d45b27211f3615f86570f99252628a8330928f4bec310888287b3127c1ec4943a2b210c2434c4af10d102e6a5f83bc816302e40588024928352dc066478b84ae1e2a49fc47525fd08061498200927b171c2db80c48a4f0f0c29383c6926f2e449e28baa8407080c69c43fd8c860ff210ac6bd0d920852499d3bd13b237748624931859624b616a9344826702d4099813500cd24ae0639098924f15a42b680c4924b05e40cd492387de18ea48fc3d324ea224248ec3ef2309246e65093c51865246622d8840845719cc1154229825a08a2139c273034d245e3d380d892271184856491188a62a4a487c449089e33a2485c26d1fdd112e22589098c8e1aea341c58907a908b61cb863304590a162f794432096158414282810d06058c09795b6920f4e540b1473b82c61cea482c45312a11a263a193950602566412386890e750dee3a1837a92071a0c1234901811253ba47fc5c50b6a031246cd485116d06de25981b70e7a59942e3865b11b123f62709050908f454c63e4827858e209a3bcc779108d23ee0c78195053d23e6362856f066e4bea47ac2c91bad23be2b986e4800f1dc43de40038006001a2dec0030b791dc60018770908b000c42248478006211a42ec00310b91de600187788eeb000c3ba467d800619f2474c2c9058e28e2473c4550aae1ae2472cd8f26b2469a471c6530cb6088243bc39724d2123c18d887691ab0b3c050964491931244444c45d0da121263a89442907f1174963482d88ba31c20fac8a50de207d48fe4827858a2e5240ec4490985202e5b287d1199910269db8408900746bc60847559c2e1c864288d5082bb1d2c0ae46afa35e2f92337c0990cd60e8c5c2466d889e190c87093048c230afc17f44d58b4e005a24bc4b3036d104e3a19395036d10362e48796836f1cf434181b687ff0b2caeb4385a62245fc6964383858e47821bdc5610601057682585ef0d0615840ae82fd0ad618aa1bcc755232d0c4670b830a8273079412a8138861f125cb01430d93e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21443d3884f227a357ca9d94090136000a036c44901f602940778dc100da0f6c1ef8bb50b2e29ea1bed17d166901b607d84b908ce370424e84bf10a21e9c42780a501de12b46e68dbf1ab60df42eb96671b2239b43358890800745f406c891500da000a1bec49d097e215440f8851043628fc6af8a3509760c744c8837d1462534c51780610c7a094c0f291991409373607d84b908ce370424e84bf109e029407784ad05aa5144799866b0bae073c6af858b1cda224621088909b83353407d8dc91b81372e8be8b389b930f6c1ef8cc09b8303ec183c4b908ce029487e8307213136fe261884f227244f451e8d4f12d254ec70e827b171103ee07d892d01f635344fe40fb81f636e60eb80a49b6f45f4516458ba27244f425693bf2a76162c70e4d91893a1304427913d095a4efcb33953b0b1712146e640fb9a9a029407d858b1b2210cc4c3458b893a03bc260884f0b16369e0e78d5e9b230f7c24e80ef097e213c2c58a3d15420b544c2c9bb1309360618480a49abf127426088510f4e2534380830d143125368be8a2681f702946a68d5f01de0ae422481cf1ad2253419f82d3113e03ea6afc0a501de35340e78d690892357a6b4cbd914862c8c24f830c9abf357c4a6ca2d105e2a921ecca43129a0f626afc2d30b45357608293e89ab738b47994d4f947a595c5cc4d4d814a12e46a3874928ca34d423394c1089203bc87e83db07be30f4b2b8a7a9a6b0294698c5af07812d7615282a916b934b654383e114e9029605292a48d1f1d5c3474991889a26424e3d285138d025e04b94669a5710741de43bf877e4e1a0fcc2ad03f1241e3a1890684030aec10044138966104a200c44f08011cde22d87369a4b10ec18948ed85a223b2142c74505091ce63a1873890871d2c421447d8e8a11f229dc7430a75348e16a917291db029c4764d219956347e2ee86bc99d332bc1f08cde837b2ec41f08bbc814b02940de8d2f2c8e0b1c1628b92998b2a244828a8c996b0b1c1648a3698cf0a9cb314be5893a586c6a849fd88b6261ea1c89870a8a14b24f9c2c7059228fa4f5c2c705960b2452140a58972029407a49d7858e0b2451e40a5837a02944e9c59b1241273e15389fc814b02941ef81bd1a5e591c366c2c50d9925ee3a287e512f52686224965692f70af430c810508ea1c642dc812f065e4fa248dc2c705962f0a35ec4491e6511fe4d287fc837b02940de847f123625ec5d18c8514ce31bc1f08c810d7a4eb46438e1710991af6637845105a612e4641818d2cae026461483b5190e2614a2885d70cd61af24bdc91b014a11fc0de83db07be31e463a8a6512f64eb463d8981934a213624f88b50f66214470e93912a7612fc33585d7013221324bdc3db07be31d463c8c7715922144452884b03a22cea48dc0a508fe06f448d8c6f07c21144640859b190e321424e8957ac1a12fa48dc0a508fe06f41ed8c7907b60f7c63a859b18f612744d2872091af28cc53788d714e511fe25c80f51236116c052892d08fe27744f64943867e515a48dc1bd1236321449bd3651905246e25c891b01e9162e16b858a923706f405289430b3611240de8d2f2872175c48d897f1ab224da48dc91b1949250e1ef8c9d26ca326a48fcac9123b0ad44d088508b2f0b5425c94511e66165c0c645f3895a250a2cbc5d70132247a07dc18d013203ea0dec1bd2549162e19f84ad227a44e40728099287245642eb9483086110a64dd8f32837b24742cb81bd1746321c16a86f3085227ac59e816b13d62cf43ab8d2f13b630a45f695cb0562562a214c597037a321c64184531a5e274a0dec91d0b2e02941ed85f30b1606f469789db125a2e8463d8c27167610a45f5492d867e116ca2b458b814a165c1ed8d2f12f634bc2f98597123a12c4069833f0b5e50e48ac89290b16175c2f6861913021bcc496898512ae2eaa4c2c4531e65255e6188bf5168a255c3a94619857a041438d45f3814a165c48e83db0eae34bc4bd8d2f0eae12c4069833f0b5e50e48ac858b0bae17b430c82fb130224b42f94981930a328a347c659295221ac371868f025d17ce2f989d6923b165c052847f25491a6604c869e88ff11fc5d18c871902142624e880d0a1222ea23fc4b107b60f7c63a8c9f067e34bc4c3943907a230bc2a2847f0866116c9e28c9a8b2f165c95245a3831a026448e4597aac6029417485971106168c64083db18ea0cfc95986950b5e107c6d9838e8b473aec6cf888305d207341f083df190631bc22992b30bea16bc20f90ad18ce34822cbc2e9039a165c64d8c8108a60f6c63a89dd067e4acc6978099083e260434c966305622d0a2cbc2e9039a0f841ef8c8318de114c4ee833f256634bc04c841f18522334b318bed05621a6459e40fb895a0cfca1c915901f610c2034cf9d0c5a453ca01806d00d2165c2d1877893230c74200491f8cd6247a4bad17d169120ce32e86550442089234fc33f258a1a7a377d29b139e22b21ecc49f098221443d3884f227a036406d806d04de0f64072809b0005029695286ef106602942768d2f134e2e722cdc2e90b3520ce3c086ee8b3717bca84859a8ddf029441986ef09da24366428ca5168e127448646ef83a220cc052844912e9029637780a5124334bc3d6d6552c8d1e8e0ea82648ebf127449084c08ddf1d7c05283bd013234bc0e686ef134e) (ReplayFast.packedGroup 6 0x6ec24e84c110a21e9c8be845093031964a9e445181de34bc24e84c110a21e9cb2189af0bae214c3cf94391676114417294bf29b1255e2f9891d000603bc6978981130a255c1ef86cd134a458c5bb49a5a2c624145b949858376000a4c0c1bb13e20f7c6178c9b12f2327a272c9712bce13946e54971934e2ce24abc957054a26044b895e718d52606152961e92af1d7c5bd8b39054e255a4b8c45313f6130c16288510f4e372a4abc2c513f501ee3ba807a923f289c2d38aa28f0b0b7c91247718ee21e1248ec667254924663009438922b0f7cb2c48dda2fa44d45a448cfa35e45f459548cb95460c345154841856a2372377c4530fa21a6451383df12e21cca34cd60d1591199e0e180028c8b1f4415a8d8316e517ce0e3800288df41ac182908688530b349cb43d9909e214489e87a723ca0f621dfc5a71a110df60508606860f45f403794de837b3544052d1812b95017646787a48007000c05280ef00ba28dc24f8db9177a06f45e18d47177e114cb2b84bf17262144a3288a51782201c0e78b16837b000c05280ef00ba28dc6dc82d708522ec40de84511a22130c23796570cd6214404c8b930f4e0e8c072405d80ba029407784ad1b72000c25c8307151a2a1c6a38a8908a60df454587490792519435a83bf08ea29742eb88cd149652bc4f38a210b224b0428d82b12cc6102c04c8d2d16061a8a1bec30700060294077805d151a03bc6a3936515110c1e22480a5060e351c24f805d01de36e400195f1132a026416c82590d261a7c9938ce913d23032183c449014a000c6dc805d06fa127cb2b95f10132168c18383e10be6313c6268d31186d17ce34f8ce928ca32b2183c05d014a000c25c8307189e313469a874913510c1e052800300ba17cc04c8db90d3e191434e9465060d19166578557097e214c3bd80991ca2303450083a28be7338c8c78ebb1895168e24f895686fb127c66f8d4719b6114c25f96572be221446248099114a519434e837d19b9017616a80a501de36e4001805d1a3e2a1a02ec2d51b72000c052805d05aa12742248d511a2a595caf888510cd6312404c87a7074646bc603405d901a1c0445d83e10f7220d402e8d2086fb0e8c3228c06860f31341d18e51181503968d78b8280bb127c16980e5060e12fa001c05d07be0f6c00180a506fa36e45da8bd701de28f42148bd91a8e247c5ea442985ae10a21bec05d07be0f6c0528db906fa351c2d189fd1981168e1be8db900ba0f7c1ed8003014a0b542d18cbf0853112421445a381de0b5424e83df07b6260434c8a7a86fb36e402e83df07b6000c052837d01de17cc6838d09197e2a8c22982d30b46595c75d8c648be703bc1ef85f326ca2a822f9c4490ccd0df66dc805d07be0f6c00180a505aa03bc1be8d07130a32fa1bec49d0be60df234cc9a5116a2462333c49f06f917ce21982d5093a26045c489a511950df648e84be81ff208c98640fb97b6212c58f405d80ba03ec6dc8003014a03bc51e8a41056a1bba02ec0a501fe351c07d8db900ba000c077845b06fa130424e84ed15550df642788512272229448a849d05aa210207fc0031b7202940e781d301f603bc40e885110aa1e9c452877d129a17cc25d86150ab22a9c4258a2881f7017400180a5093e13044278851227a229407f80fb1a8e116c0e7837d1b4654ea1becbdf10962c8a07dc0ff093e1304427913d1b72017407d837d0866199c4ee8eba8ccf127c260884f227a199c34c953a81f703fc24f84c110a2229400180a5039e03ec61e884b2cae2c4a07dc0a501f60c2475d40fb814a000c6dc81cf01fe038407d492f987a03843998d4e81ff127c260884f227a017416980e5013203fc22d952481ff017407f849f0982213c89e82d301ca0c1e04c830681ff0b4c6dc805d014a168c07f466788a62f721bec49f08a624ba183c4332a490176052805d060e0df418380a5000601740eb84c301de21444528a410e6628f2183c449093e130442888a5014a000c183805d03ae351c3338bd90e662f7a333c0a5000601740eb8667187a127c2608851114a03843998dbe8ccf127c260884f22723874335913d2a760264052800300ba075c1d1849f0982214445280e11b7e1ccc4e0437d81de114451a405d88920c1c052805d1b72130c6a388510f4e073c077889080bb36e402e80a5060e351c00184c310a222943d3837d22fa2ffca0181cf13910df60708701039e0df202ec4c310a21e9c05283071a8e03bc0eb805d039e224202ecd81014a000c183869303ae09646a395f10132074c1d192ab261e199c02e4c3dacae2e725ffd65718d92e26229845114f927064b48b8c81ff0c0c85040fb8986214445287a7109e0b6444880fb01fe35a2183c449060d24565558733154922466af8db6903f1524a0b45f3942e1ccc509459792d2295225dc59d0b4228aa1ecd17d162503ee4b48b8d0e662e22036c6510189000e05281d70892029407d8d4d00060f6c1ef8dc9176a03bc24e8d5128a20b5453d88510cd6595c0c687a7187a02648d783a317fd000e052806d1a9a03bc00183d9039e03bc26188510f4e213c89e8db7093e0b4cb2b80e50132372c349825903a6093498785f28007000c38082d501de130c42781cf03a6357c1be84bb0b150df626188510f4e357cb2b837c800703bc0e78002897709644e040038986)) (q (ReplayFast.packedGroup 6 0x24ba380c4b90e6a03bca6088031aa2127c3808a9090071cd4a6084b910a21e9c401870187be1d2416e8413121e1c0239ad4c102ba03bc0a2ca91149a05144af415d893e1cd209dc1cf02ba04d4001827502752cc61ef885496071be415d92bf02ee046414c83bc8277079415d82e31606322c1ef8b2f191e16ac00d8c8d09864a9406984b7285a2cc442a8ad92332041434d813b23712cc6171825510aa2b62597c3df09d92c0e17189f482bb04d4001815d04ea2c0a595c4611fc90f6e8d783da84eb10fc24d84bf109e214410d87a707da036c13a80d893c3278425f47718ee2018a581c4b701de2fbc4ff87af115e25a4ab09383191e1d2c564d581191525a600d896907be0744645415d82ba073c525c49b087e12fc429879f10a21e9c18a8952922b46bc528415d9496057424c849f14d25304aad8a91122a2a4a0aec4bf1cc22b240e7815d19152b2600d94c119dd292e42887a7039e27fe8d78bee90ab214c3bd88550efa15648b2944f29f1243621f91de91bb2bbc67c481d83ca0954a7e9198826b243409a800313fe207424d843f097e21443d382ed11b920765b487b122fa2f2c3d38851103a0f7c0e38cf293ff27fc500c49b087e3ac24ffc78113fd22460f282e101a634e40bb82bb285a22424ffc1bb179527c658e8e11164127a68988b30936f2c643e88bc893031d545b349518892314cb2b8a90921b2f9409a4841887e254213ac3fb04ea4fd2337c3af1d19187630e865929d10c5621f9576826b0c5400184b9026a19bc9e18c91193e03d489b843f07be0c34428885313d22d24452879f17f21ccc6528841280a30d2420c6f70576034c17081e5257e50b40bb88411123095c32c942b2a7a055c14c93269083000c648843f09721db4380c46121f919be00180ef03865904337843f097e21443d3870107be073c6b4891d11211c06552891d17b119beb208cf3061a073c5b44135862a000c25c849d0cde03d4420843f097e213c42891390f4e379409a9643185e0f7c38081bb172104d6170849d087e12fc42888a50f4e213c41c917d026a27c41ef8733037624344ff86f7057a079495992bf013205ec1b18981136e1d4a4f8c1bb168504d624e843f097e21443d391af22fa0b84452884f1072034c09a83df0e021ccc5c08bad162a0aec0f28d39256605dc04c829913e2260612b898093e32eac4dbc67122b904d624e84bf10a21e9c8be82e1109e44e40698ba917e62d0ca4782bb03ca326c9598257015a02cc70b8c9d1a721964a9e81349083127464583df0e020c345d281bb167d19be077866f0386127421f84bf10a20ea442083df1b4d21063d381cf129919be077849d0cde11244f8466f81de070c24e884107be3984380884f10a228e489e87a72cce54ec8d7866e90832a445e28449093a12fcaf8945110a2026433587a70746200a39ac9b70142479439a913d07be210467849f193e22a441ef8701038628e24f8d65718a60f7c380830d172a06e459849b798ae26dc62949dd99e21f445b1495f8e662a5246bd1af14990c560e3831487530b5c69e43158752000c18a88d701de257c648913710a21e9c4ee495f862a03bc4af9137087e213c42891390f4e37948be81d1165e2c544ff945104ae0af40f2866b12e6484a4afc31501de4f0c0e8895f1aa127760e8897491af000c46b831492bf21443d3917d13b9235e07788d7192240ec65248d781de235c89b88510f4e45f40e8903b168d235e24e80ef0eaa323a18ac4b9062915ce375824b049215cc2b394168753000c46b80ef2786006c25f884f10a2214c89c87a704361e7c4af89f119220fb406d80d907f609d41d492d493e303bc00d93c5140230ac17089f0940338b499d49f181de006c25a94770199257e00188d701de4f0c00d84bf10a21e9c0e8875291af59044af8453097e21443d3917d11ae27c40eb8baf123a29ca4f8c1d71921235e4af89f1286e19c40eb88d693e307440eb8b3e92bf257c4f89137109e44f41c381d714dd27c60eb8c8c92bf257c55449dd81de2cfa405c80b19e925fe077897f194926be221867128a1257e5ee8cf7123b0b4c69e46c38ff65412333c2cb058a313a2f9c3e1098517c616582c91519017675d85f10edd000e001891d1a5e199c2f986c300ba257c4ee8d95135d277669781bb13ba27c416293ab189d27c69d58ce526a22d7a4eed3ab19bd257e5f286678d86000c02e866712be36540dd89c092bf199c02e85f30972000c4af8d6f190d273e8d78bec9383321c59e849d037926be4d38c4e92bf12743aa8c848d87000c02e8667123a0b94a6c8099135e1b0c333805d190e257c63349af9a5e06ec24e8d5110b620144d78453278a23ac61449af90b6201442887a711d61d4a4d4ccc514cd26963ad88de930b45fc4034971ab9628824abd1af17c51d7e8d78a4a8d9b04240c344e5a35e3022260ca4b1ca22a22212c425083a1b8a228c5a11939017602e891d0d86000a1edcbf30e662fda07fc2652159017648e800305ca34bca6c80990be601740dd80ff07be1b341ed897108920a94b3143dba2c6273c59a40ff8006247402e81bb1a5e1d7c272405d92ae17cc48e800301de34bc0dd80ff07b60f7c6178c9f168631d4168849d22fa116c02e40ff800624742f981bb01de114464f8b4912ea1684186806f01fe1eaa228c003123a) (q (ReplayFast.packedGroup 6 0x586c5334175887e06e4261801b000612e43b686af0d6a118489b884f10a244e43d3880d0dde19c44d58727223e27045d185d702e91bbe89a8c828d6b32043bf8cda8d5f06e4952463783720c3c24e84c30036000c6658c7d05960a9c44c89050cbe0ffc5418ccd18062ee46d282bd03ca095c4b941b981de130c00d81b90c6d19fe95a95ca837319fc1d49137109e214489c87a7101a28dc0dc89708cff0ea454346378036000c5418ccb038611244d68bb8861f000c00d84c30c6e0c3c89b88510f4e19fc70b9135190919fe0778636861f332c66780ef061e31f2322c5dd26f918de00d8637075244dcb068a8a8c6f127400d80030eaa333a261c0030036130c5008be519a118c623f87a48987191431884c3003644dc42887a70cfe18dca2e80ef138119fe318913710a21e9c261801b01de37ec64246458036130c3189137109e44e40778c871906523c0e38ba28c6f03bc4e746318986006c001853381de31f2261c4c3003614cc3229137109e214489e87a7235e18c4a2e863712e1191689b88510c6e385c5454637a26e213c89e8387123a321c0e28bc28c631d7c1c38c0c8a67130c00d81d7190e0ea44d444c38006006c0eb8c7c874b007c06c83ad074a1c9223fc83922b9007e3d2801f0f5110f68cb8bac87bf19fc6a2881f1b350f662d382b3060d05166cf85e7285e220c17480d30df218c431b8945053e05140bf4383814e028c52c430d893e2352142c0a70cf6457200fc831003d09d615e865910d6095c0f285b90b5a53a40ab88ee82bb51fc06641358c9a416a00dc15d04ea006c09a8003054e0c343a18285232e509c18a849b226e214442d87a7100a45f44408b3516260f7c1c14315904e591a186c01b02ba09d409a800314020c34ab1887316ca2d8c1ef8532861b226418a8a9314461e9c22987b110a2130c51c83df28820c320aec47f04ea006c15382ed026a000c25c815d093610fc89b885110b61e9c452880522fa22041ec82e928b210f43228d4b166a360c59b443d858e477a0aec2a705da12e40ae945913ba10f44db8d4b0d5e1ff444089e90fa2315a357c7a7114a45f47088b66887b0b1c3d8843d16cd11fe13a801b026a000c500847e8c8b27d44f8447f85da12e4153880b08fe26dc8cb81c70edd11fe16387b105e627ec23f8b6682bb22640ae87d1144509d600d8135000609d450082ed0972191420982e901e919160dd864507be1e042998bc68c8b06ec0e88781178909d600d80030c8a09d40dd87811791191613a8003003607440dd8471165e2f122cbc0d31b9e095c58193ee88170aec95f440990b6201442887a7054e46bc4408be887b70b1cad143d985da4a92186c8991521057644c8a94828b004c1de40fba6b61fca00dc01b026a000c07d814504ea0ba459f917d00de1eac3d3882310a227d42cb4145a54a03ee0778135028a006c001815d01f61d2421f849b097e21443d384b903ae0c344a683df21fa11846d4886b08e6164420585d70d690c3625c843f093612fc051891d0e9208a480e84610b56070c1ec4229856e02fc4e881e504a6074ca9f40fb826a0f6c2e8843f093612fc42887a701f61d3c0e18229129a12ec1ef91068453509c39a40fb887e126c25f884f107210240518229123a10fc24d84bf10a222943d380fb0d320c32204c8cb0dde1912186d17d164105760a2801b026a05743a4800329820c342d5825f12a20f7c850430d826a05743a482b705ba000c25c844908c2396c25981b5283e1cf438c85fb0bea10242e7829326be1474129821282bb04d400194c102ba12ccaad830d152a1bbc549430d93ba127c1868b670d322d9218ad17d144508a67b2860107a619ac1998414828b006c09a8003028a03bc18a822913fe2cfc3d587a700de208c42895630b2f322c1ef8e610b424c320a2c4b9028a03d2114c229062b126c21f8a81097d08a659f87d1191d051600d81350006530413a81450e9212cc8cb80910452556c4a88597093e288c4178a38845312e42248b2a828b05144ee849f1cc221443d388a50e66233a09dc2cd0451006e09d8315039e04d400192a505d21abc00d88550e02126c21f84bf10a2214c452879f280a200a4afc18f15f524be0388318922b1b7c36e8ebc90ab0aec37c87430cb221ac9ca85b50a75200e61787331865006e3578135254a12dc17480030036072c42a849b097e214c401879f2809235e17480d30576220c6cf952126be151406284090c62063c9f748559916323456c83df10aa5962401cc2f18622cc4563470199162cbc64746af826a025495243dba98204d20aec15d15222cbc54a4315827604d400183150d5e126c21f8a4b097e213c42888390f4e229440180a70e020f6c46b8743110619ac8ae48d78e02126c21f84bf10a21e9c52584b705d246bc5f98bf507be21540e58abe8e03292ca2c8700900746bc5f04701893610fc25f88530f3e21443d391af17c256445fa46af97de30ac4ff89690f4a1ebc89e88af15ce29a4174841328b22b24647431583760c522cbcd51109e214489e87a70d5e479446b43158276000c09a8701087e126c25f88530f3e21443d394c10b2e1d2407780bf062a24541ef8803014e405a401d1af1489165e00181350e02530439a80ef087e126c25f8851114a1e9c48a83df0e66165a39ac43f093612fc42888a5123a) (ReplayFast.packedGroup 6 0x9fc63f45d99afe30b4167917d0f4a44f42ec8d19191124066bf8a6b0e2630b4477829b026632543f68c8891df35fc4178c7e8e27006415e81e50e26094ca3281d30452070c99983a325a2005400495f28e271c4c6bf8a6b04fe04cc5d38c8905a619fc68c47139afe31fc2d08d7f10160ac48be882f0f562e9c3ed81c10e262b6a00cc01901e923ae2218e0691b70b14152957c91a3573c3fe48cf872e4bc424783ef049d232e9269504916355e4b2348818b1e21ee25a928b138e198a3b4c49505d21da2269d24d13c50e6e69784b51b4a0e5c1ea80b30cc6468ca8e919d064a0d8a197c4b5072e0cbc1ea40ad8dee1254069839b03ca0af417092b31a5e02b4269919d244234340ec458f857a57dc2c742f185e2480442dc2cb17a5215624784210cc51da637b873b896a034c1cb92b3091e24048ac45fd895a4bc4197c663138e1e5a099c4af092a0e5c945842f078e362c19b832f07de365c09944e78b861c5a13fc4b32a51091e3b4926882fb0b9c3a1956d09ce09fc14185fd048e05f406245fd8e8619448e644e789ce17f439d45c38b66170c0c94853a7da2a3c21d80cc9083170c4ac48278876598a40fc7fb08da579240cc9a716651ec633c8b708e4f0a94393469b8592458a34bc67125f2523a13ac75704e903963a2887b12f5030e3f2874501ca030c34d86968e2702a437b89df0f62062a115c22b26fd1a2616595ac8bef1d0c2fb406d8e8601b2216c17928990cee216893f06764622326c2e323724c9c40f874081cf44f407345f785ce1a24239939f0e7a17dc4834645856a19348d7916f29d517665a0880b22fa20bc2d087ab174e208c300943918e60eee1ee83ba8ac305dc9b54413966620bc5cb437b8ab21912036d395057e1584209837b051617648e9806d0e31176623a85b511fe1c4c483863a8b272a7c630881916e116164178bce872b085c385924882e70e542ec859302e6161240cd5d922f9202e0378b4089cb526c272857890070fb421c883a8fe746bc60747b197e205a415e87848ebf1d7c4398ba68ebf20bc3d88c9287fb0fb41fe46afa67622c435740fb894610e41f680fa8e4f1c9c9bc47358bba2342393d3fd13c50bfe15e82fe8e4b1d2c9c1422b91721f8c45b87ef04551c7e37983ed25da4cea380c4930c311ad603794c922f90c8616381dd0642278a357c4392ac91a9e0c987408d071c6c8c485190b9e161c34146458c1e0ebc8b2463788ae0692299c88b0335139615f85c50a261c7a1b6d0cf21ee0db477a44c385aa1912260c517043111fe3a684590d161aca204c74d27610cf63458480828b220c0a286a6817310242608023067a126c05c80a709861d0c441866b226e11fc42744c381720cf40dc801b014e126c89b884f10b620e44029131190619dc20840b9867a06e405c801b09c90cf60dc833c88134a940dcc0ef0172006c00181b9081210fc89b965710a21e9c0e78970837331140dc8a5c89831304261801b0d5d139689b885b100a0bdc61444c189860cf605c801b000631144d38c7c82eb02e400d800302ea03bc260843f093636ac19e44c1988a300c06e8c7c867b2f8c5f682c51b4105d60ba80b9000602fc011801b067a1d0c260830d01223e5a260cc4508132684541433d867a126c21f84c1081220647288c4a8813595c5f1433d9506300c666849f1ca105d60ba80b900360cf489b885110b61e9c40280ef139e10246b68956867b000c00d80b902ea333c6228c03235e1e9c3fe8d6d0a650c3605380a314b905d605c801b000605d421f913710a21e9c3af965712ad05d66678c45061a2a0a072c7450fca186426e81748173008c00d80030c6e039419e84e5087e44dc429879f01711a5e34b8193025e279a272c4e51afe31f2272c6f9057a4afc3a488db04a6220c2c6869b032604144f3851d27dd0cf631b802301ca558400d8003067a558435a849b226e21443d384e5139d1ad663e8c03199a197c8d78453058e1ea45dc879f12810cf6011800309721d24224846101223f92072c6370972039407a80230b56000c25c874904a6112448941758bd60cf2072c01b000603940ba9137109e214489e87a7235e1ad20bacc7d11322a0a072c6370046006c001874902ea44dc42887a70ebe24748cb80e482eb2a0c24f81748ddf5304011417582ea300a31bc0030036008c26186370d5f44dc42d88052c1a0bdc64244e58d5e139235acbed2c761d7a31bcccf18fa226454186371806025466586b5199a1a3497d859716ae4d4416386011771165e12b81e501a6165c6e781792856194c14b46b5a6ca333a357c4531d6118de63e88991506333c25c865f2aa20b1c6668bb91a7e352a261c0ef0006006c261913710a21e9c00d8e17151638b469e44c3999e0c3c0778a82861f127c3aa41759ca24fdc66640238036008c0018cd102ea280464341758006006c0118cd102ea10fc077899482eb008c00d800302ea0c3c54682b90dee334489b88510f4e086c8d78c0d04a6079495f95cb20b62d7c31e818f04250c3e66881b9a26e24e469e41758006006c0118cd120763392011c1b90046006c0018175061e2104614430f887e0b4433d8d1482eb19e463e40238c6e05d421f81b9061e006c26182e10d5e0af40f28257112227044b980231aa91abe00d913710a2216c3d3880511d6273a261c3a9226e)))) (q (q (ReplayFast.packedGroup 6 0x11cc435859104ea30b400b9375172d0d9e00c82fb033e1ce413a8cd906ce03bc64c957922c50d9e39c82750eae164c4ed8cec85f700640eb85b30032067c07a8145193231fc64a85eb185a0b44339910522fa067c40587a50f561ea489c88230ef61cac394846b0bae50e48fa886f07a631cc1ce834708aa0bec35c8591076e0d9c1dc45eb81ea34bc2d9801901ea067c63f81451932322464a917d0f4a44e4a4781c7174d05163a280c3028916ce3b4819f0e2603d400c8717028a55e42d94145857a367c07285eb02891c5e0cf8019018633648be87a70ffa278c38b47138e261da615282cb11a20bca389c0190e8a1c4c1638717838e2f4a389c7450b65187624a87570b7e1c5c328943d050255b43f28163298a0312269c07500e61de2183c2b1060d04069ae83c502021cf20cfc01903ae134c5a0819f1031134e0cf84d317e2269c5f344d38032134c0cf8c2d2b9a075456d44d38032067c46d84d282bb23b4053843b02b9134e8d787a70ffa278c0e38b96833f00640eb819e861734bc607419f8032071c0cf8bf116820c2c56d8109174e05ac15580190d6a31fc24a85bf09a61d5c38b863d2109134e0cf8b4117e20c2c56d81bf1929067e389819f0c3a134c5c3461d803211f446895a313c6216a0cfc61d01ea0c2c136819e8e272ca458d869f858e197a0cfc2e10032558c5858bd316e2307c08482c722c633640cf85bf26ba0f147cd93dd01d91a5e04c92b28c3b0b2c30e865f1835187615380f505960bcc3fd913926761ff43d38d2f0fe516ce8b18cd88617075400cc0190b6633fc5b58d7f19260c2c62d80ef12262a62185c61d003216cc67f8d7f19262dac077830b1531187600c8d7f192618743898cfa8c3b006430e8b05183206fc5b5461d9afe00640e98c928b6700645b58d7f19260ac42d98cfb1a8e339c077843b1532173e05196628b6700645b58d7f19260ac40778a990d4202840518c5b28ca339a29fcd7322864e4a225c39722f5104e25688ce8777094c0f295fb0af252b429f88c2865f113c48441fb85624e6201ac03502ce3b0c56d40199afe00640fd80ef168107ee00c80ef00321bdc22581fb065e125429d432f9afe0cbc64c81fb185a0b4400c844b056231fc2d0917d00de1e943d591391046369404c8de5191216cc1dd8c7308b650e4a40852c83f700642258d7f03f6104c37b82bd257e05a415885a1060d112e6bf801903f60cbc5d3882f18fe1254440432f889600641de80991afe0ac419785b38d423252225cd7f003207ec5d3882f18fe112c0998768889712dc15e86f7015a4afa0fdc01901de07ea13dc5591b7907ee00c8d7f0dee07ec13d8c7f092a112c29d4585889a381a29dc2e501a612d46d2839710aa1cea225cd7f003207ec13d841398fe12541cd432f8dfe464c8cb427b8b422fc4405917d0f561f6c4ef81c115b507ee0fd8d7f17e20aac00c8ba702d620bc63f827b185a0774166958d03f218f41978c990de61fc4ae0432f892a1bfc8c988832ada1c5c2d9816284f735fc00c81fb174e20bc63f84952ac20cba0fdcd7f17e232540fd81bf15b508ae221869683f707046bf8019174e23bc24a832f1afe2fc45d388ef192a0aac0fd8c2d1c0a1e74ac88133191107ee00c8d7f17e232546978803191106fe32391af22f207ea0cfce73270a0f1200ccd7f003208ac5a08a25082606fc0e18d7f168209ec5998b711636067c0e98ab284f7097c0f2861c837f104c5b884a505ae35fc5a08b6d2a2e0b640f282531fde224c22581bf15661564227860704f61ae2225c2d916da07941298fef112650dc5b08b1b0bba497404c83a30cd61a7c4738b4e882735fc5a081c3165235fc5a0871316e22c6c2ee8b6d286e545c9c9925d16c222dc04c877b0d3e2d3c2ab844a845703d40e1841301ea28ec2fa822b0eb6237c24a882f150908ae2fa801908262a7c51d94c701ea2a6c0e9882f150a12542ee8a110a7608ac52f453b83ca094caa0863d089e214a209c0f50386173c00c853b01ea16143ad88df092a241c20989138cfe51b2483cbd3105e33622c2c0190a76241c2c2849512263174a1b85fd18a1244ea3687b9117644ec9c98bce920f006429d8c611a060284480c2b10d41173e07a81c30b9d214e9b795ca8b9f14ec07a85cf0e26214c2ee939324ba22d405087a7235e2f9a429cb97170e35945e745858b0a44ec209c413188d173e00c85cf01e914ee07a81c301ea17d4185853a8c3b0ae40e9861c8617573c185453b80322f4ca63882f19b2125429d87a52b9514ee89e8d190a751c4e3ad95228beb03d42ecc3092a45173e5e994c7105e3364a9184950eb6340cae3853b8bfa33b20dac0d10ab60f749c787a0803335fc00c81b5168228943a482dd0a762ccc16780a10b9e2d8425793af0e7a2db433595c88b9f028416784a30b5710ec303453b944a16ac129946516da11845b082290886028c80141b58e2617643a481b52b961ea43cf8853095e0f3c542882f232e28ea0dac5d90e2606d416e8749095e0f3c9d791970a7616162c28cd48a770ac429d8ac1082514ee5608c46836b176438885d90e26006416e8749057a1bdc9c381b5232e173c2fa871904be074c29d92c1269214747618abd105e2bca2e7c2dd0e920af42599387036a1cf42fa871926be173a2ecc7131afe29ac4808ba70bb2) (ReplayFast.packedGroup 6 0x3bdc87f837721f102765d38c9702d6376a008cab300222bca047cc1d165230145c384d517e1020e041804080232c242d3801081073afc1d78f211e4a053c743408198fe324c1ee8c7280db2bbc67e403b99762d3c5fe8c3b176631cc3788320806b072c0ea85d080332c2456d8abd058e471200ad03d216e054476e401196122b6c5628abd160e0b1c85f40078032345c00c81bb013a03bc00a8019013a001c01a889103ba0044036817101865334040812d11be11cc4358659112207cc15f81970432020c145803a802b077400c8007013a00d44488011251e04fc036817110d619640f980c3002a04b4041c1970d5a060437f908b1e5a40bc286802f02261f0c442864f0c5a24bc846403ba80e04fa01cd52718e5005656d86791615004600c809d03ba001c01a88910e86030ca668659057e00ecafb8473002200e40c7888b002a020c36f86dd011e36741c683532c8e31ca047c019057e001c04e80350cb200ecafb8473002200e40ee8891018605c43a194cd0102063c00a808301a6358c36f812d01d23ea47c380c71d39020e00395f708ee11cc04e8019057e37fc145820101d9005644580c302e25334040812d011e082400a813f20d6419479483b12c8e31fa01cc03923d621d201cd44701d9004601a8007007657dc2398475003202740ee88910e86030ca6680810cb2034c15f86f70012046401c813f03360a4c14693ef01da1b7c36e86c9001a14949f48915084e00441a29647089a31ca01dc019013a077400380351122196415f819701060864145803b027e014c959403b803202740ee8007006a22440618743299a020432c8197057e020c10c81db02e20e5414592b3013204ec3f787ff122a00ec05a82f7136900ee00c8197000e020c1ca809d006a22443a18659057e0864a2e86df051600ec2b083ca80774acc006898712ce00ea041c019032e06442e28591013a077400380351122030c3a194cd0102517432c80d3057e1bdc041962303f20cc436e86df036907e601a80070cb200640cb86f7057e027406981dd1122030c3a194cd0102064404196230dba1b7c2c8945d006e06d63c0839118fe324c0da8c728107020c946808f2442002409f8ec30db60fda040d64715b500d601a81dd013a080c135829702e202040fc906f096236749ce813f00a610c400494e71f890a5e0038019295e027434a88d68407001c01a809d040634bc23083b9215a08347f24203813a00d400c8007057e1bdc95f81910e3107e6352954708c20ee485540358032074401a4081818605c40968d7f15b500d604e876d03f2079c0ee826b077a12dc16d801901a6001c0618171059a020438684e5006a063c1014035872a00d48f540818eda02741de82db01a6001c00c82bf0102065c0c796291a7211dc100c81300cd020604e876d096e0b6c00c8007057e02041098217011e080438784e5006b591c01a41f98eda02741de82db03ba00640698007057e079458180b7285a0ee40fc86550cba0a5a0fcc1e50132084c11e80cd25f61e743d0879f0bae1e9c3be87ff05ee31fc64a8c9315b60dec06c41dd83960062061c0c3174d05c661680c3a79a591a04ec019039e03d2003c019039e00640dd800680bf197c5f34007803207441db80c3185a001c1e3405ba63a14ca003cba708b632645f881dd1926177491c8c890de60ab4166801903ee036c3d287a90fe21f9c0b881f90a1a27f44be818118e60ab4433858500be018402d809d000e47ca22dc06d00310f1e06183b7185a32544668bf0876f0edc0cf43b98876243a1dbc0c305f74f3432f40c38032074406192dd05f6324c5d38bf114d646bc3d2913906cf34bca3c8c8885f74b7417d430b85960c2a17dc0c305960bec185c28505ee1fec89c94792b360c2c52742fb8cbe3062061c0c305f60d9c64c956114d50d9e00c82bf06ce55844aa9455149e28ec547863d058e416c39f883686cf307c34f8bd285f7030c17d8d7719310bee1648d770cbe307a142c65f170d030e0618c99192a2e9c5f882e3050a29ac69792b319120264475428598fe2fc464a82d32b8e46bc64487a910621dec4c88401065e31cc18d85532a0d030e0618c1b0d3e2f3a061c0c3033f1e045c340c38cbe09dcaa440198032067c15e80c329ea352414287b116810a1600c819f057a030ca72863d092a16fcafb94f5050a0bec1b38c95185a113c16886732972224c44a913904361cac23483f9063649a217dc2850de600640cf82bd0186539431e85bf092a53d41b382fb1a5e3224250933507260f1a1b3c67905090bee00c80df01850a1600c819f057a030c6a494f5193222c400c80c3033e0af46a494e50c7a0a146978ced2922572a142c019018653d40cf82bd1a923264aea964681bf53d407a40c38032075c06f819f00322d0406187570cb221ac13a87390b5a16e459982a716e244d43d28839050a2d84a5484bd025e159c34786e50866116c1308d71169e018455940c381be00640cf8b410f622db406180e5028a2ccc5b087ed1449037e00c81d700320bec0cf873904ea037c63f86671195037e1b382fb00de0ac41db82d101be1e9441c8285056201bc00c8757033e037c3d4879f10d616e42d68659077252a425e812f0ace1b94371826108b6458c63980d115b50ee68b18c88850b128414243b780321d5c0cf88df08ee)) (q (ReplayFast.packedGroup 6 0x8c4813888f0159047625b82e90cc64acc4048878823321ec82140b5857a02d2076c7390289032622285f2815f583c05740c3892a17242c740b790f6371a05ac49529ca034c25a822c8167125411694e4813b05dc8da4093854e36b4047c5d729a1020e3ab8081892a237a036c49b058a0aa4486405f84fa07da01dc2c90cbd00669298186801717640054015829e3d8a005c00b17e2001cabf8c9680231f744ef400bab36002c0dd819e8017001cacd8c1d001630646208b288017071c005819f17e1002e00380f50032325c01d82e1001611cc07680b71a4a3222005c01900160e840e881d5168225f40e38ba7002232640038c9715b6042400a87968077001c00c959d192d00660038011003219e468240198022001c0e89257038e0bc43fe88a526c500560b582ab0c0a164430d8627270a061c83187db0bbe17844558591270a1c1402086410c960f9c415884480233744005c0070016004400a8019039e070c0e98ab316122b145798abd160a2c2c155916d094a03bc50840198022002c003805f0016001c0088015003206ec0e093e515662c2456d8b0b05564ffa00cc00b000e004400a80190396001c9f2803b16b2335c63f8b5d1776246c178816b03ea1ff201dc00727ca00ec64b8b6f002e2f4201dc00727ca020415780830e12228c457880505e22d045d38c93193227dc61640158022002c003803b002a073c0e18b6f16522d6458d8b6b16e20abc8b684a501de289200ac0110016001c00a805f983a30145f88c1f05520a5c9ff4015802200ec0058007002a06ec9f28b6f16e22d0415793fe802b0524008800b03b200540cb806d000e1dac02f90bc802b0044005806d000e1dac02f90bd00be001c3b585a9002a14442e585892c2a020202fc149000e09940408083000e017c64b4083855e1c2445188af227220141788ba719260d9c64c40818102341467e8c97153a25845e84081855e1c2445188af227220141788ba7192632649c98a6a80db001cacd948680bf03840038d05061633f201dc0110016001c0c085d127ca00ec0e1805f00da30746028b871832307c15984c3109501b6003818127ca1744084830920c1017e0a48f512a463e0418282da8077001c0c093e50ba21dac01d9061021230745f88c1f24b24ffa01dc14920be3fc2008c1d103ae07540e3803b000e004201dc1d703a2002c01d8b29168219845b8403b838e075c0e88007011e071c0eb81d10016001c01d82ab02120bc43fe87d9114a017ca6d806f0cc2336202fcbd110962eea01dcb4102122d0404e8c7e80730cc410040358506479a008cb0915662b6c57984d51579002e00385f5002200e402f81d30396070401a93e50016056c09f800727ca00ec93388f928f900ee76b909d027e1b2c2ba90a506e600ea005c5f50022017c0e9800703964f9401a81c100720ef406986f900da079c21782c1047e05fc005923d1f7901b600393e50292059c7398ed7215e3cdc84e906b212614041d6852a80bf17d407780390bea00441de84b705d2001c03681bb00320204a4d94170106024c02f92670166145c19b40b385d22be43b786c5111a0924141819a80bf001c2fa80110102024c1de806d010606ec25b82e92936505c00c80390166220c3b786db00be4bdc0938161034a003202fc0072cbe521c04893cd050a017c0968fa4816717d401c83bd05d2034c37c82410e6223ec57c40939b3e4bec362876e81070ba406986f903320644288829f0b9609042c392fa8103001c2fa801100da06ec00c8039077a02040598083028e414c97d40838bea0ef4008803900da001c0dd801901020ba406986f91d86499c47d82410ac20a2408e8298810306ec1de809905d2034c37c800703ce3b0c47d824111061dbc06181710232067c0968d6a80db17d40088039077a001c2e893e503b201b40418f812cbe2c2455981b515b501b60d894a2807317d400883bd01320ba406986f9000e024c04081bb039e072c00c826d04ca51f405b8239046a1b7c36e88fb00fe3af42b0829900da00e422681dc80db3af41c880372b6626d403682f70ffe1e7c06480b502a2052c7d540b5808218347cf4081812617d400883bd01de04840e08165000e4f9417480d30246220c3b786df011e096c21781ad0a5a07c405a82fb010107c65a7875f195106b616086df0df20034009817f053e021c0f894ef09c20e3c196811906a60772091c007293e0ba406986f9048208f439895b113da004c8e9837a824317d400883bd05d2034c37c8007293e07640d6826505821f3a049c5f500220ef417480d30df2001c01a85d1033206440e7829f046a0992008c5f501260dac4a381c703aa075c0e883bd06be108c0038011068a090421182e901a61be40038ec30246048426f800b06f705fc160829e80230b6ca2c801086d7186c3138d9e86bf17d41de894703aa075c11e8264868b2c2455985a715e507e68579039029a41aa00cc1f900310cc6198836b06d90cc61b2837106e63b92190c16504d90b6e8578ed7029e41aa14bcc1d0b3a3062101cef52b0a0d7c7744201ac963bca0fccb0915e6167458241dd99762bbc5fe4083a7ca3b5c84e8f37215e020c8358e73029e424c1d68af281073b0c0418b09156606d66208b0481072d0463f8bf115b60424041413f8ede42f208cd52d2325044e930832a816b) (q (ReplayFast.packedGroup 6 0x175c25f8d5910a2073c087415f861e112400184ad079e0b4c0c6809911a6073c24f84bf10a21e9cb2b95cb166d04fe0368083003604fc0eb8d47000602540af8003089237ec3aa87a90f5e11a441888af07f6500c18d955282bf11240af413f80da006c0eb816f02e205bc09f800302ee4d9427683e1101229f20bbc1cf145505d6553845302bd04fe0b7813f02e32a849b28aa2827f000c0c095cb0f4e1ebc42888af0192202409f416f816e000a0b3c3e11fa9057e55189b11555056e0b59380829f52a43a5868b108604542f38965018a15ac371413f943e201c53f411d8bba1eda076c59f05661cd205bc495026617f204ed4f50ddd020e05b809d0106006c51780ed170a10fc1d49657171e4fdc5bf40ed816e020c0ba809d003628bc6a38b8f0187112405240b781062e2c00d8a2f093e02dc5c280c3171a34f413783848187020c00d8a2f286e2e3c0ba8711013902de041801b145e127c05b8755171902de0418b8b08a605d404e801b145e12541e080a5171d02d62578724813b020c00d8a2f11322e02041c01b013a01b40eb81b9012a02d405b844904be168c24f8bdf010644f45738b9d05b2266a05bc0b5148612740dc80950eaa290205ac1b9012a1d3c05a80b7039e074c1ef8449093e595c25f8b13130a2e6205bc1b9012a02d46a38095179244dc427913d15ce4fdc5ce40b59a8e28f45208a39226e21444528807039e2862057d45d04e902b64b286e2813b006c04e806c814b50a4275409d813a28fc0528bdd0892127cb2b84bf173605bc42740a5889206e451f849f097212fc05688511c2e2f6a04ec1b908a6027424f80af014a02d416c81e504a61a645ef8fef25b102d6229965726ca2e72052c1b9092a103424f8453014a0b640f28253097e213c4288fef0f4e572c59140a5893e114c25f80a501d902be0dc809d08a612e405681cf08a6127c25f88510f4e385cae58b20815b0adc24a874909e20f04821822908c2407405180a1172a170c1d1409d813a4d94520409d88a612541e48a43093a12fc42887a72b96345c50c4083909e3542036d2a5003701b404e8083003603bc5c0401b815a03bc00d40ad81de02b405b8bad016a2ea405680b7175a049c58a903b015e2e9205bc2bd092a19646d480b6815b2eac0569365175902b65d58453097202b45d780c3093a2c5407ec0a5097d02b605684b90239025624a89a48037006c5d14083812a03bc04e806d1702008c0418ba5175e127489b885104361d545d682bd0b7e53f46e34083810602d45d64083975e020c5d58453278a34bc5c840b5816a2eba076cb23163e25e4589409d81de03b404e806d029e2fcc09f80fd1a2e2fdc07e903b09da2fbc1f0880917d504fe5f98b25027e2fd422980fd097204745f782b11c4a350a09fcb2501fa0a6c5fb9259027d053e04a80ec81fb006c5f640ed81de02740368bf9093a02cc04e806d00462fe407e8bf3101a22ec41a913701da2fba07ec0ef013a01b40118bf9093a559c059c75517ed0276059806d013902be174800301fa52a405781218cb60cda04ec0ef096e0ba425c80b9012a4acc1cb83d101320ccc04e844924ea0474056814f10b21dbc335812103964a4c856412182b6126c89b9183082904761748133023a216204ec0b9096e4a2c2fd82e925660e5c1e88055085e1be409082bb013a165c0af96350e7600340db895b08ea47ac1e5821510be0cda0afd4a912ca02ba090c0b905360e5c25b83d106660ba49598099012a03bc090814f02be056e6478127167d053e64e903b1915048605c84b7251617ec17492b3072e0f44217809501de0474a54841d12ca0cdc090945303b1051e31880da828b029c33b914d109d04fe0a780da82474edc49e4117868e540a087c7a70eaa572c5be40b3821e02e425c80ef092a0af406984b501662202087c02300da043c16a94d10bae1af2087c97f027e03bc65294d10bae17b447181d1024640ec3aa84491bf6324423487a50f521e2ca5487e1106230d4110810f07f610a42b5831b15c6045c292413f81de329425a887b29a2198c92285470c06163409f83c512de4aa481d89fd192104fe64f8ca50246049ea468806824703bc5a4406d80da1e040918a011709048e69789a716fd04063a28d9f1106151417487e515ca16fc08041199c4a44da076c4952ace17f205ac49d0ea901b63c0806d01720bb409180b5023203b40564119816a0ba409186ad05da12e408c876f11061ab425c846108924acc0a3823d2159048e05a81230233025405ac2ed0d5a12e405a876d024e0af408c4127920a4d945ef40b5920a4d9405a8bde80db02e43c0812700da051409f84b705d20bb433180ad25660ccc04c81470b2e056c0afd137109e20e4245415b978a2f246208b18829f45bc403414794020c520a2c09500db01b43d682e1096a21ec33192b32516151cb1a86030b1a0f149b58325053101b6036813f94022f1a036c08329a204fc2eb806c827f53442f488e3096a198c17081e504ae4acc8938571027e07a4372413f82be50640ab406dacaa11247998bdf173e01b45e5412793a62484091c2e909620bb425c81330cc64a2c08e92b3085e0d1c695885912ca52a419b812128a60764057c4b10cc60d1c49e80ae82434adc1e285c70a22076413086e8815b125415e84b705d21be4069928b0e76) (ReplayFast.packedGroup 6 0xa6c059405d8026020c00d8167097202e40368a4717ea114c48e965717de2f8405b83b4802707340e3805d0172073430e874b03e6059c37c822901a60ba469985512ab2220c1de85e703a2004a0e6d59b0a1646bc3d388511b5601740b382290402322c0e68c9c840312dc05c805d02ce0a6c3318c8f067e032463c405d84820a8c02e820105d202e425c827f256606dc0998099121e598a100c201048202e413f89f30cbd090605c820100ba059c6d5813319190806114845305d21a5c7034125859204920f8c2c9040101762858167097207c40da8dab0cbe33d416382c517b6017463441f182ce07c2114d2a502cf059c0dcc27f0171059e0b387110171059e03682290036020c0b38d47037240ec1878a4c8373295448e8c1482cf06e4a60816726ca0c3c52941678972308452a8c23123a114c60a8091101230042338166845355fc6d591af0f4a44f4114874f1a8e03bca138a9515ce315a114c0ef235e1e9c4288229093e3542008c2ad00de168400841c5a2c6042413c827c836f36ac00d410189361d5412081011b5606dc0008a550002226448e8bf7038a020a120c49b0eaa36ac0db80010482027452a83a9184909066d581b70002090452383a917f109066d581b7000202e444c956714a906de05c8dab036d040605c94f502024a92009c01304820dea157c0832afe2f7a14bca3d1482384451b429384361dca0c6c67b0319010e015804285130b1c0d34285856e0eea13ec2b10d69056e166815a84eb10cc198425f80b223ea127c4e91ab907a616481e880db07cc03640678526019a11fc4730d8d08d60a488c0845b0ab410a4229836a2a9a10ac49f1c7503ee378864301f5084e18e8c76840b169c2284201858e29020fec59f19c907d653680c914c907c60da8ca083d30b5c1698bae83cf01f44e3915883bb0b8c12841b7a86a006a0dad1af0f4e2144223895d107506b66528c91086a0c4a0cfc6812329063646c8de4801b0034a764187994a524c6194131991e02ac6194125858a298208fc9c916bd044624c9432821f4a7c2a4949681d715042be408192ea321a027c399124d000625c800101ea07cc0e1806c8087010c0a591470261009e26e84df1081003602c8212800302e40f9806d286a0002001c35d21d500060f9806d030e465c0f9806d0006003412b878b03ca061c1d082e501c206740878da5096a53442fc86632ae60d8c893804f004e0c941a7868702ae249c27d811f131e00040888081008100063de87c5249e203c00091fb1ee502067b4905d1d821ac482040778daa085a006c003001a09840c3808101c207cc036819d035a049437080eb089244747be90591e963c04286802f00ca00fc03b8795031a1efc6f38110831b067495881b10f2243c4283911a824b06b40f9806d0972000c0068261030e0204070819d031a03ac09289d5033e443c7be90591e963c0487e802f0369067e35686cf033d049618c92b10249067e25c845f069e03840ce8da5012a0154a7792cf236607bc0cf84fb1ebe00043cc92650f1221b40db93251e3d06de78396771d9906d63348793000103ae0dd8e7701d6359c1e2418d800607cc036818705ca12c4a6c84250cc504960ce8319036204947488f2702a23d32092c18d1e0e3a6c7788ef9024a3c320c6c18d21e63dfc892910306ba141a0c6c1511ed201048229063024b0d6c28340eb83760b9406981fd040a39dc08f92ad0b9a0f1204ac4b50cc500360f9806d038207cc03681bb0006061c0f9806d035a369404a80eb001a47ac0c640eb81d6198c20e8db4812b1bb4372841f012a003409241ad83e601b4001865b0ca6067e12794d0831b4bf410b4125a3d604920c3c1f300da54ac0f9806d01de12e40bd876a8303263c97e8af882f71bdc0bd400381de02e40f9806d286a02e40c0800303e601b40dd818709721dbc1d080e101a606742248f7d1e96397c87e818d1b4a03ac02a94d1028a00048d184750f2a493c1a7918710520f940cf9115078a18341c0910e833f397c1a5861721ba459c887418d933e36920c3c1812512000e25c876f03e601b4172800329b234bc08788c5030e070413584492159061e0f9806d000606ec25c841d0382119c19283c52a1e0e2a0c0c0b90dee07cc036817b892a05161cd853a821f05ec8da409589c21374355406d821e020c48e806d0036020c08780b9028a025489b88510f4e073c81d818082eb1be425983d6828b247405c814529ea44dc42881751c2e2aac4d78aa682eb53040a2d03b028a02e421f913702ea061c427885122721e9c10d948f2b96416c40d8a2c830f2a844d88aa8828b40ec20184b908c202e421f82b7028a094c3888aa3154e44dc428821b030e20741dd9361142d061e89b88510f4e0606ae58a2a828b02e421f849b0e222a9c530913707da05120b8c3830199057e4a7884e821f01b40eb806d039e006c041806d021e057c24f80b902e2260422480fc82ef22b417c80da81fb127c07e4171812a12540b88b632c9226c41e48b6882e3125404a849f056205dc67784bf2cae213c62982d903ca094c1e48fef02e105de04a849507920ac425c8171121e26c20b8c49f1c9e33da0afc0b91522057c0e78a2282bf057c0938a9482bf0254488849513620f2454b413f8fb607ea087c13f00da075c041815f0892000c24f80b725e2))))) (q (q (q (ReplayFast.packedGroup 6 0x30cc1be80cd08d21e7410d947b071105063b38fe48263000400f833f192e115c07881310d4646143499261131104c600f833f22b104060008c97003e115c08080f102620fc4910863682631a8c8c2869312d904060008c97003e115ca9280011942113c9478c85192e007c22b8119256e04044dc401f8002325c0b18c8f026229c425180a3003e0fb422e8ca1086605042f28c331b62571c335826f082254e406d4163800204c45388c97003e11746508c8f286e32920a0c001099a325a00fc001192e03fc0008c97191e028c0a0843b003e222465095c704de598a0afc43b07da128c1d2401f8002323c21d80a3192e12442658c85203a10ec25180e1017e27446d891eb0cd63f546bd8565003e38b20a2d28f248d05060008ca5026229c40a088bb192e12a416b8119193a50dc68c8ca10f661e9c9c885d70bba2eb494583d5190a12348be81872c4a2d1c0d08bf682831ee41c341018ba226340e581972522040209ccbf702722b82098c00101e2325a08cc001192e12a408c847726ea2eb40788a7105a604c42d78c8e8263128c05185aa8233000464b80f114e20464963883f08ae328464787ed286e30cca388ca48233000464b84cd0ec61d446508ca5286e1bd46474117887a3292088c001192e12444458c85069e0ca4195902909ba00240808b4700de3d1474683751e7d04060dd81cb02863af457040ff81e229c206fc4930eb2133a06ec0bf01b9032637d86fd018901c62b8856d0ad215d422e874d0a0a03240a092c7092e343c23a82c305d20b7439b810101fe037c038811114e2323c0988c33025a02fc21d8ffc822302fc06e8c2b14b20e0cb3540dd825a3fec05080a714d101c62ba856d0ae211743a692c708ea040468785050ad203240a084750e6e15b424b82e905860a2c05f80dd00e229846938c5680e30aa417787fd114a01c4aa7870681bf15d42b6857108ba1d3496384750202125c16e8d0f0a0a15a406481411192044456380df159d044639b856d092e0ba405f856d092e0a2c06e40ff8aea15b42b8845d0e9a4b1c23a8101092e0b74174828b1a1e03242828737017e15a42ba814101ba03fa080c74d092e0a2c6e286d7090218ec19b40ff973a2e445188b95055203f6051882681bb10bc2b68569018a058c31d865301223f0c7d282271f1103263a680c901b9037e5658ad322a21cca041c4930105037617382688193240c9d040c3a92a54ea05cc1650afd02de05b90a9216502de31e8857215242d2059c5a114cd00e601c827501660db41b490d681670dd4b0840a58aae47fa049c43718f1020e3ac8300804712849b3401b85c62162009c59f0b3a2cf2007c43907f90006000800f038e006a007c00f093a1d54041400f801e03bc011801301061bfc00d800f09721dac00980b9072e369425a83d12076305cad2841d0382112407f4083801e03bc041800f0172008c052809317ed029600780b902f6006a041c01b001e02e4011801302f63092007c023016e1274052800f0eaa2952007c023014a294404180c30172008c00d84b9101212b4059809114921124331800f07c249d47ea40c38046006c0dd8a1b0562046452640a5889202dc05280b707521274011801b037606f459340b78046004c52b84490026008c00d81bb01fa2cb2041c0230106127405c80b7148e0b2c1538dad0bae4bc46d0843f149902de05c802311320ea40618bee8107004c5fc889914ad008e22480c9045a008c06e80b701de020a05bc50b016d037611680230172006c00986f7092a46bc3d387fd01ba381c70780990386004c6d28a7281bb051453140238046032624e89e0814b029405c402381920ab400d80131b56085404180ef2b4a237401140c98172125400d82ad002646bc3d382150ffa214425f80c92b4a04440da880901660bdc554800f03e9032605c80130736590205bc013194a037463640b38bfe045a041c013037101b636c824c80bb22947084023802606b45fc401b80da03bc0418013004602dc059806d0036037c0648d2f1262559c32f805c81bf004c01180b70166559c0af40b780da03bc05b40c98cc22e9205bc0b30026008c05b849d00da12d400d80d30106534443d85d701920ab4a8f805c8193004c01183970dee125424783eb013a112c5d2831b08921f1a05bc06d0166006c0098bd902ce008c8d78bcb0f4e21440648809176d02ce009802301660b54036801b29a2175c4c189f8816701b400d850b00da03bc009802300da006c0698083235e1ea43d388310ffa0f6c6528c910dee125422484b12ace21ec43b409daace02da041c1b700db004c059806d0106037c521406d813a12743aa809d016601b405c80df14aa11244d8956714a1037e24e91af0f4e1c8204ec0b300da004c52b81b9017202cc036801314ae36ac0e68a97013a02da059c0b30402020a059c30f02de08a403681010172127c06f820101663052114c06d123a0904114884d0f4e46bc2848c20848302e403680b7045308042848c1082df01b40b780130482559c05c416f80da2474009822902de09061008c248453004c60b8201889208b206fc0b90972037a0e6c06d0026295c53989eb0cbd06e62858aaa82cf36ac041415f80260aba059cd51095a057a02ec0830a162eb2009c0131ba202e2009c1b91afe004c00d816700ba02e40368a47093e) (ReplayFast.packedGroup 6 0x56141bb836121cd04ee222813a87470d741d144bf84d6373c13644bd85c61a9a1a8c281288d0c5e1a8893313b20c5a25dca891132320a25ccd7f15ad12de252916c826f222c10c851b026d123e2478aea89632b7c9b2801e895b01745048ad9003e35041ed405d854e017450b941116010176153805d0f02281202ecd5728221ff402e8afc893f037424eca5917220b4c1ed8c2a8937424c84e83ad1e6d097e18680a11505090e121825e8933324408e8a68892b37c427f42139936084c1ee90ce891f282c5768d412bc10d46499848f06d20d44776448f9dca0d74864448b877606e4169831489030afc2da8924836f06dc1da80f319010ed60db91350f4a44f41da8ccb2c76122a1dad1350f5e22bc153867919be12040db845919b61aa41da80f11d762a1c5608c48891703c45434481890219e466f448189022a1c0db848f19b6141462480a109160a9cb31844d195601c4ac1448f89022a1c164848b2bc20ed475d8c49054e2b02245cccb054e1204a088a86890303c40db446ba622190c9054461800e0e6222fc2cb1db1116e40b88fe88a7124c2dd4451892616c2225c45929520cf434586eb0dce144c19b4447888e0bec1cc875b0359111e2238c9b0eb23272223c7650ec2341a222c0f1088e040422281bb01fd11263308110888b11140038c4102f5111e003817b08e21116077830084e71f8c139443f889a2baa21ec2a70d410ffe2ce87f8855b0ab43dd8379212e2d9c15383ff01e228aa1ffc379212e12841ff8b210596524c59b81e504ae0b7c7f7919086f3001c16d42ad96c610f4513827d055a0bc484b8b7507b60b2416b82d316862ddc1bc8b1c887b03c413e42ad855a10f421984590b9e2d8a21ed1af0f4a44f421e8b632bb60e1c59a850516ed10f621c957f16e910e625380de886f2d541c38b4c886b115c37a443181420bdc40f96728853124c267441f8386073c1d8841f03ae06f42cf80070749107e00387f9074907f61cb84a903f90efeae584fd0f4907f645989c707a9047e08f83bf0b4207f21dfc3bf19bd105625d8a210b3e2a2a208c91f150d10368708702880b0b6c321827482d305a418343f786120fc63e882a28417082c92a43e9871a0df46b6830887cf0b6c1518d6d05c90f960c3830f0e660cb21f1c1bd0b3a07321f0c579240a52aa1ebc00123890f2e1b483ca85e30f5c52880f105e10f6e25180a32c890f5e1eb889917e50f5e07982f080030004a07400b8002002a003c001000d0f46000880a879f00042af43cb80020fa21e4c0012ba90f1e00093e487830004abc43bb80024f521dcc00128750ede00093cc876b00048c643b180022c6a1d4c00114750e960008bd0874700041f1439b800227ba1ccc00119f90e560008d00871b000466b4385800233521c0c001137d0df60008c4686f7000461d436d800230b21b5c00118bd0d9e0008c6086c700045b0435f800232c21abc00119910d4e0008c88868b00046734331800233aa197c00114f10cb60008a84862b0004535430f80022a62185c001192d0c260008c7e8603000463942fb8002324a17cc00119290bc60008c1885cb000459942db80022dba16cc00114490abe0008b58854700045a0427d80022daa13ac00116d909060008ab2845b000456d422980022c22113c001161508560008af28403000457441f580022c1a0e6c001177506f60008bcc837300045d341b78002334a0dac00118b506b60008cfa830f000454e417b800232ea0b7c0011931059e0008cfe82c7000466c4145800234120a0c00116e104ee0008cb68273000465e41318002268a08cc0011951045e0008cb8822300045fe410180022eca07fc001169d03362c084048127129416480a12a664794138934a803f000464b80ff0126007c63c80cd0f36034408c40cd819a32940808c9d094a024c89c81bb237e2eb2049c001003e31e464b80890126323c22c8ca1020232742ab80cd194a2d1c0788a71094a44ecae58c330f4a1ea489c879f0ef646fc068832f02722eb2080c10103aa2b82080c01f18f2018443381d1276903360008c970112133421e8001192e02240498c8f086603c453884cd1d7630cc05080cd2cc61e6c13893b50fd604ec08c40938002325c07f80010146128c0448433003e31e464b84cd01261ecc3da821b0f3e20f408083ed07f60d5c065410188665942049c3872a36045a044c1110202323c00f8093011104460008101191e325c07880a314e102260008c970952040464780f114e20444044928f026235ec1cb815f190902260008101192e03c400f811114e2323c0448d891f22057c6428491072e149a044c00114e2325c2548c8f248e02f46be8d791af602240af9049190904c69478f9100aa0f42088d013028a3f52080c01f18f204042268111190a0c7479d806f168e007c63c8c85063a113477180610233072c57041118002325c8d381018002325c00f8c79089a04440588fd51d4e01841ae837515c23f4c7ef81d50382072c26b90290da2363cacf92f0816340fc01b88e4803f02c40008c97003e0cfc45940b1820200046428c97003e115c08c8c9d02623284227814112322eb4078882f14e22d1c2b080b11f22346c050869d186502c6000801f0232325c22b8ca1089e050448c8bad01e229c4169833f0132058c43480b1064e0e220b1cca1089e)) (q (ReplayFast.packedGroup 6 0x29ca06eca3309561d1c0818dc314b209ac06e40c180ce03c40dd80c12c8e0b0c30889ea8183310c0dd806701e20302046c60f075e184a044c4590e9a4ebc08a868b102e0d44408852d27e61464371405d80ba0afc37f808b03a206dc02c806701e2072c0dd81cf01122b745368ba9011a13343ac8747088e327ca1b8c8b130e1c7463a857f261e115475e408d89261c6c31e82d30ac6322c25384cf08b2115c0468c9b052631d2044c1d100ce03c40dd808880bb074403380f10376073c02e808914d901760e7805d003e0ad40e581d115ba06ec03380f102c206542668e170f66546c64584e3067e31d40308866832b2b74169819507b6322a0cac4a71bf61ea43d3879f011a034426785af18e901760e881cf0376019c078816105a6591a02cc06701e207440dd81cf00b201740b0ca3d11322ea202ec067039e06ec0e581d101e2022c0cb819500b20174044c9d72c8d01760788add14da01742a5801f0112385c046c79d0f66546c645845701a231d2044ce170f66546c2548d1d1916133c2d7888b011231d202ec1b701e229b4266805d0f66385c223888b089e26e202ed51b1916138c1a3833f133a31d44c5803880b306540cb808b00ce03c40e581bb039e0164266805d011a1e045338ad702c2007c0cd8c870e9a320c2ac866c83374e4c0c7ce171169058656b81070eb213cc6878c83041610646438559031d02360468ba280bb019c02c808b01e207440dd816100ba066c3a3889922a20a5a0cdc9eb2c8d01760b0806700b206540cb81d1039606ec0e78abb07fe007c3ac84f31756082c290855900b905860338059099a06540cb80f103a2072c0e78d7f02c20ffc00f419994ca261c53441618eb213cc687820b0a4210640b0819915c64e4c2ee88b524ba1e9c04c8fbd02460ebc06c419980ba154c2ad8559029a31dc65185d7086a49740518c8c80bb01740c9d0af21360ebc79a418fa726177445b925d0fa63ee4063815482c318f45048a6f14e6156411585dd14d23efc3c6958321461154532405d87c215fa02cc06701e206ec02c805d0f02591c16482c513d61414518408d996a591a02ec05900ce03c40ca81cf032e152c04581d1039606ec00f805d011a116422e817900c2063c53381611745063e2ce83dd1ded05e65d08a6505a605e2046c0670952133c045888b00ce03c40ca81cf032e152c00f81bb1a3a227c2a38089011a299c6378ba3034a058616983db18f90236045888b00ce347404480f1032a073c0cb854b003e01640dd89b9015a023453240ad803e16741c881a50aa601c421d84991749023615a819702c22e8425b82d30c8a31ec0bc8beb085a1a2c0564089869e058401c405d803e2b5c5048abb056a12dc571888b095a18dc22c811502c200e456a405980ce03c40ca81cf032e152c04581cb0376016402e808d15ae0ffc044408d85ee1ff404680c183e2591a046c8a51c2212e202ec05900ba156404581cf0376072c0e8806701e206540cb854b0182222c68e92430072023485b40c180ce073c0c781cb0956133c23b847b097e42dc28b926f07a902361c8819280bb016403380f1032a073c0cb854b031e022c0e581bb1116023404483ff190501660e881cb00b2017428b83e0811b12ec060808c80bb072c0dd806701160164b0c930f039e07440788195032e152c22b805d1116063c4c7826d0332156425d8d531ac60b0c060801f191a0f6c53740c185ee1fec3fe9139114a03020ccc2091fd5030625d8d531c2212fc5ed8aa72726342a02ec4b100ba12e202cc0670116222c26480f1032a073c0cb854b03a2072c0dd857f00b212c4060848e80b3118c2bf80590182064c4c7930f13660f4c9629295073a52d20c9c26d0412064c2ac8fea832712ec63b8cc3092a29f20a6d09f029a42e430690b0829b427c0a6860b215d05e61ed8c70829b182484f4123a00224ac7684015802a3a647b5814b1ecd005600a8e95029a3a4a00ac151002903a604a835b1df5035601f921507450326020962f2b523b1204ac20300060dc41ac8eec80070dd41b980028117019c24881d1039606ec0e788b322aa345c8d38d8f1b1606440cb81990b6e271c19b85910a6e4c3c1cb84a901160a3c06a92210192364c04a40c98e9a125a04ac295012a09b413582190326077431e809909620bdc3fe88a523fa10f45874095852a122493382110baa18ec9438dec8117151c064849106960a7431983ef0c720fcc14f922105c606cc10c84cf04ca0dfc372846280cf073c07a84b507c6073c9f3800b057602541a0808b05d2019c0c8812280cf073c9f384b507c602541a185610016022c1748243077a53441cb82bb03960f14033819b064a0c8c95b895f05320cdc10c865304d5022e25a83e3012a0d0c1a081bb039653446c38809072e15840e793e700160aec00381d10ed621ec92292850c061e5c1e28067019205e4a168475064a14dc1bf840b033603a401286ab0116106410484f50dc6263c0fa44b587c6002c15d81d10376073c6c280f5096a5344331854709be21ec492860289bf0f8c0e7800b01ea534425a86630a8e1584003842f05d20ef443c963510b22314a548965127a583a1f1c1d10376073c00383e305f60c2c1ff830887c70bdc3fe88a52c8e0b1c1d283e32b41130ea5a8318892b0aa424a43618ede35143b542038406) (q (ReplayFast.packedGroup 6 0x10dc34d8c70832b282c5248a65038a287a0c8cc6f14ea349c653418f8ca2195c110418d85920aa417a8daf0ffa2294708940309a22d2a0b3c6d3114a384426d8a7482c30584613837b01e2226452d416181e60dea094cc2718ee44ec532410f98ee4d9463c410b9fee042c2a7854d021d042e96d810b0472014c0ac92bb08464bec965410b9e460e3c085823902560264094823901e202fa094c35f06f6063409c410b9e46000a00cc10b0c92169400c40ef8eba272a074c4a500a103061e88308812b0aa415982a2811f0f049a986890b4e0502011c007011e008c0c3801b012a05142cd808f06d60c2c19882a7114d02561b5830b01160cc4250867b2aaa09c422f408f8046001c07781868047006c0eb92dc8037008c00d81b5032203bc18782cf011e1ecca368d1902ce351c1a2408f9c2e1182011c023068a4b74045830e8047118417d82a90036229c0da401b8016006c074830e8037118404a82fb03ca006c0698161035a51d41a28023037a068413e87d1076a023c165827f02cd023e04a82fb08c2034c0b081ad03ca006ca3a8345004606f40d0827d0fa20ed4094827f03ca006ca3a834502ce1284047872c8047025417d8129018219ac346802302cd030600d82e1237204ac04a82fb058e118402c827d0fa21b0c0b580c1076904a60c7846081d34b7404ac00701d204a43a78095035904a607481c3000e074c04a83df035903a60b3846101de0c44187401b832a0bec00d816701d206b412b866105e103a60ca801b01d20bec0b3877f1a5e0d12074c19508c20c3c09480e9035904a60ca82fb003611840b3825702520bc200dc01b05f6065612c8191835a058600380948037001c2308161047a006c12b8aef05e1006e176801a82c305841788aef08c105860b0830f08c20aa400382ed1b361dbca088ebb068905861de800705da08f411c888306c2566c17840e985f60b24af04095a6ca0e62001c203012a000c0748eea82bf097c1868c44826f09d42cf81ac823b124c0034105924607bc05e41038206041455c8af6820b167c2ce8ab0820706dc55a85a71619037e02e818681bb01640ec40d98732017407a40d78a6a4bba068c329263a101a046d0351fea031c75c408b800e03bc068808d1a5e022c6b783b72c8d03462cd808d81de023469783c12c8d03063f094d10bae069a056c6f30de20512046cd2f06da017417d8007003e022c0b7808d125a02b418081b901820164151816b0bae0ad422682d10de6036c3d291390fe21ca411196628183534402c8309000e0fc400f40ad80ba0bec003801f037650d41fb408d85f2001c00f82b5011605bc697836d0ce6444a045c05d0b360bea02ec05d0119022609382a280bb0174620805d00b2022423883b081130164046808b011219e40a0408d81de022c02c82a28117049c02e408980ba03bc00386051a9609fc0dd83c701120c241e88554811318141e395a1115e20141f4887307cd017600380ef00b735fc1854059839e022c02e80c100b6007c02c8dfb0f5e22bc15a93652536320a033cad7190615fc8118c6e80b303040e7805b003e0ad402e808b00ce03c46fd87af115e02340e781bb0396074403380f10116016402e80c100b6007c15a8dfb0f5e22bc06b80d90f521e7c3d291392726022463e8ad919221674a7586450a0a18f45f7849d28de02fc24f82bb014204b40688f871ffe07fc3fb8179026e10cc056408988b202245718987190e31ec03083dd089a3bca06cd29b1745035e6fd87af115e1e9489e82b5011a0f6ca8d92a703d214145c8408da536299a02dc0c100ce03c40e581bb039e016c9a7863d014a035c8d787a5011a44f455d8a092a362b6206bd097157e023484b80db235e254c137856317de0296254845901bd02363d4879f1062034482d84a901be1164416405b857e019c24980c100ba016404580f103a2072c0dd81cf00b62e8c5d58abb0ab202342a5871b0b2218f422786bb112a226c3d3821b0efa0364a6983ad0c2902365d5844f157615640788a33099a1d1c5d781e9094a50dc5d2808d0e5a1edc28188b5075e245a046c5d707a650e4987857f1d79016e24082bf00b602942668747011a13cc2c880dd0ab2113c08285c501ae040a082ca67023a321a081c04121ee3bcca56814b20e5035e2ac83dd0206035c0cc410385a6571c24c811d130e31ea06ec59114de320c65181e70de612942ee925d1a46057c04c83dd191a1a8c63b408d8c7a1c2c046855901ba299c643844f25e64e4a06ec44f13721aec18d8783112902365378c8319460b4c2ee93930ac622d445c8c8d0f4e1df44c380d9011a156c63b40a58902016c15f84930a961c6c2e2863d014a03745378c8d05a6158a06ec48100b60afc2a585910b8a06442ac80dd07c20afc2a585910152188c2628105020612fc3c7410589860f4ca55930f0e02264a06ec57f08c6231c687803918f61264a1b8a64814b0afc249871b094e133c22b857f118e02946418c6f0ab2018406e8ed5041a3aa2052c57f014a31dc2ad8212814b15fc2ac80a501bb02441368fba814b041432a88170986089202dc2bf09262b5c5048adf1a82571c2548ad901ba152c267819108ae016c56a857f07ba029449d40dd95be13343a384e3130e2b8c1a38ad50afe177430183dd014a440206bca6f0ab228cc20180dd01ae) (ReplayFast.packedGroup 6 0x460138069015e0c040238c7b0e8e029c5f580730022020a053c069015e009c63783010926011c63d874708a6195417f9097057a0b9c17182e9010646245d0816114ca1fb463880e518ea20bc22d8b3a80e701a4057804718f6233440181611d7631c2013c069015e0c040238c7b050e124c3a384ab02ea454c1cb829b07d610cc041883b17d6114c17f802704620a3447884792656083a023c069015e011c0b082d100e631c433d80bd0aca2992039c069015e0c0403980f114c901ce05380730105029e0578069094a011c0b080a711aa31e2053c0af00d20294180407381c201a405780470d5a04a2023c069015e032c08780cb010602bc03480bd14ca029c0658083015e01a405e8a65094a25ac18080730eba31d40688c6f089e03fc3d287ab227a44e43ed953b281246fc023809b174206ec59d82b100de16840158d7081ff02bc03480d118de45f402c8b3a81a302bc03480bd14ca0c0468b80d080e701a40578301017a299403984d901a30efc59d4073815e01a418080bd14ca129c06884330926032c041896b18de03fc4948b3b0562572c3d287a9227a20c4a9d9409008e026c0e38ba100e604045f581bf080235c418f8770820320cc22840ff80d202bc6378301017a299425380d10926032c63a805916760ac4ae5882f18721e945d0866b2272162c16f9391083a1a0c2eb955d05060af448540d180d202bc2148300819702bc03480bd14ca0c040658c790eb2425c17e87a5227a54ec04c838718e21a4c22c86b2819702bc03480bd14ca0b5c2528301019631d43b183db18e21a4c22c86b301325912065c0af00d2299418083ff09f231ba05ec069015e03c418040b58866454a057c0f303ae001c0bd80af017a04ec19780b502c2001c0bd874f0272129446a40bd82760cbc003817b003602f409c819b083d02f609d832f016a0584167800702f60b7406593af0179032e16e813b065e02d40b080a1000e05ec04195510222032c257938d0e7a0344930830303a60164970818104010346804825d079e15fc80f40cb817e119440a901c816b001c0bd813b065e006c0e1810105a6066c09c80b51d7602f61ed835e816b006c09d832f000e05ec0e18101033604e43a780afa6ca020a03dc2c7284501a6b2382c700f601a416480f1146901ee44c867900f6120c034407b815e01a42558bfb05ce01ec53d80b514fe1d1c24982ff0e7a2924335887314ea05f40418d0f0866273446d863d09ce058205ac16700d102be33c80af00b22d52057c0690c6a02bc0dd8b52815f01a45fd80af03762d42057c0af037601a40c68a1e80f73694300937b1ec900ae0c4818b005605b403d40af81e201a6003817b0552032c19780bd015e01a409c80cb065e0b24003817b01a202d400d935100b203fa068c32f0592578404140cb815e01a409c813b038e040416395590106001caf0817a815f269c0b0406980d2022c03480af000e05ec16582a906be128422f951f0cf6175c0b082e125660f4c32f912703ca0442034c00702f60aa41978069017b50441af4069865e1294003817b05960aa409882f30f82117ca8f87fd0136027c2eb85310f4e22949788069023102be057816122621fec89c8de501160d7a057c0af0106095c22440af8efe34bc1af40a7a86e31c2041c117010603cc63b40838106226453e408381e2045a008c0f10022020c0798a65174227140528c708107425c0414011a12e0044041c0f317d500463ac8493235e1e943d4913d106200449a787cd057e020cacc80f30bee18f45328c7b2b4e416ca9d816118e20264348813d08b20cec8b5401181e6005c63a8c6f14ca2cec0088ad50c6a31ec1c3953b28da31c404c88f702c1021ea4880da80db111463a405388ea598200bc6ff0c0a005c01184930eae4b1c37f8605002e008c84b849300a61b6415c87a280a71bfc30280170046117405280f1017e4cf484b84930eae021c8c489970e36034436a81d7038e07549c280a700da3b0c6ce8317032229dc02940a78dfe181400b8023212e0242036c6ff0c0a008c0ea80f1017e01b40af8f88810f1bfc30280170046117421980a501e202fc99e9097031e1d5c1508091010e18ac2df931d0e2a071c0ea86e5273a4e14761806d02be598a043c6ff0c0a005c01186d50c4a36ea036c05300da281c0538a0e80db028c0508acc80a70d547c740178eae065c2dc85ad02ae001c2498199017a005c2b386d50dc204bc38d81ed0502092412580530209005e0cb80070b7e02f422e931d086602bc2e081d5270a02940eb8199092616e42d681570b2211f40e3806d0132065418b80170db20a84b314017a61e021c76182c3002e283456b82a728222bc200bc0cb1406282400b8a04832b001c057806d014a066405e845d032e17040ea8099038e10cc2df81d708fa06440ca81e90197181c70384a50946305a036c0af0122065c2e080af000e07540e385b90b5a055c24980bd00da4c3c2df845d263a4e1405281d7062e032c15882a7167501b601a806c817b143c0034087a61e09341248055010e02f20ccc0f1000d065e0c78757038e001c08e8dbb231218ac36b8196831f063c00341978daa1afc14182810ae5063e0c7861b1b75032e22e8433267a425c30280f10322036c3d287a9227a1e7c0cb8f8d1f263e1411b80ca832f065453b847d0146)))) (q (q (ReplayFast.packedGroup 6 0x400c80230036071c017800d012a0edcaf0837d070a51640b18689030100be19682d909aa0ea2011c019000e017420a83bb2389006600380df00450006006805b000e016400c800105a605ac049801b078e1744041814901820a94a8287270ff61ff43ff913d22721f64452879f2726550c072814501ee00bc1c6836b00d6014405088f52c7611b403a833101c6014c0ef83950ede1dd42278787222a033c03184668183001c1e3801b02d6007c18480ed05661c246ed816f114622ac0b987db26f201ac1b68709115220c445186f105a61fc40f081df227a4a9c07391e506a601d4234805305f2190c22791130cea16f41fc4093803200040ce800d00b6016430281d500460acc0498309015b169c42580ab91561f6c06040938c0a008c15982d3033a038426a920107ae4d5caf0821507020df43fd85a50b3218fc096913d0fc21facae880a1012658ec11785310cf9000600c80e1001a016c0558605038e008c0dc8001235a0732055c01901c20034003801b010607041d281b900024d42044c0af0311020e003800d00b2016c1e385d10106007c044801905661c24455877d114620e489c822d06da0c2400d80e1014202ac00880ad00a605bc4dd9390815b26d405f9007204a1b7c80d40ab8c2a183c05785d728720f4c1a989b506660fb4251840e811308b400d82f90ede190c2ac912b2a6a448a041c00d00b2016c00380d901c2001c07a401981c2003402d800700b20a8c1bc80190762071c07a401980b2003415182c906f20b940ce95e104ea006402980e9028100661bc82a305520384055400d80b6001c02c81d3083e075c00d83c700ba020c169800d00320de4157824105ca050409685dd272612dc13988b88033041c00c80ed02c5006608382b302d602b4169808901da212c6ed8871044e0e6c1b3801911464df401787e102e61fc42ed80da820f0dac114853f028902263eb87db227222ac9c9884b0289020e00d83e5065a0b6409f88aa801b0164003805b0386074c0eb83c70ba20b7420f800d04820b940968082801b107c02c800700b6070c0e981d700360f1c2e8808900160acc38488ab0fb600340fd8214801b107c0b5801b05661c2445587db1ac2041c37882d311461fc40ed82dd009a0adc9be85d70966507caa58741060a07e4936800c81b7056c0ef81e109a5022616e83b9010712ccaa5846e80b70224041800700b5020e02c800701120b6c00581d3083e075c00d805d030e572c3d2913d2272546c9c98331028a014c041408998c60164044801b03ae025445787090b22063c98882f9106e22f40e38137078a4d7418d80db011626d4ab2835281b70c5416983db06a6036c4a5816e831f0164044801b03ae071c09b82c7012a508a09bcd7f0371022602c805d011204dc3fc418da292085a09bc59f05b20b4c30283db26ca066c1b1813700a605020bbc1770e11022602e8059083e02241d4805d05b2001c2cf83150c0a47141dd8d4b0791022615a834d00b2107c0444189802218520c0c08b06ad03060dc80c126f105f63a783de8157122c15183b105ca0d8c16c84a301564b24900417ba2721f84aab87f082f3186c91f4175815e048487b4063869e018a008c55b002105b61b7801082cf1154008416186d200420afc3730021055e2208010829f0d74008413d86b2004209dc335002104e61bb801082630dd4008412f86e20042094c55d002104862ab801081f7209407d40d586ba035208ec2ab0d99033636280cc805b00b41e540d78092035a08dc4ef049d046608e8618822f08c4088411588a2001a088c453000d043e078805c820b0bfc00340ffa12e001a073c2cd01cd01c6250871e80a7036c47984590a0a1d34345847f22a601c4930896d0672014c7f28fdd1f9e46141b2801080e3036c659828b067a1164282874d00e2351c34586e70dc6248c19b856f04c903d604a83bb22c203961e395a080e301c406dcd47011603d2038c68b0e9a116403888f30a0a12bc11f84ce80e31a2c3a68459029e32cc1458281067a52a406d80e500e214f42bd865b0981036e13080da81cb048437140db8e9a112a069c44d0021030e08f80c3082a1042068d0052146031c76a40cb9f123ee40638e9e817b3f547c780c71d4900e601c8391002102ee008857f007102be1ee8010814f0ebc8344085a3aa150c2bb4083896601641bc841f000e0e54114855900ba061c3028303056220bc1c6866324ea2b0422790a3050a0daa039c25704c6085a030c0610021000e1c78003002101b6078805d038e006a034c49b1e5e0eac798404787160c5c0084027863a004603480af0602011c63d802718e201b46598281051610245d0874d13da141408a868b08b2004463c82b501b61ebc45785ef22a611fc63a86d118de25b44098645105e53ac05d8beb167618f40f7811b043101b605780690022043a013c069015e011c63d830100e60b8c013801118f2212463a87330fa2228c59d806d227a06ec532951b174101ce0138403015e01a40088c7902c202f453292a70f661e9c8be8b3b037605e2013c0af00d231bc03480af06021244201801118f20ad40238c7b09561be421d80db0f4a1ea489e8831004e04d41fe80d305d22fac041817510ee1d349f184970da209a41fa851d010a1b02013c0af00d22994180804718f612aca8d95291741) (ReplayFast.packedGroup 6 0xc1c13c95c6801701940358001038228242ac86b911361df4005400d9afe01940358059143a0ac40228a73004600dc0598a6700de0032022c0450146128c011806500d600040268111020a18f41618562809b1d1c3568403009a19946d882a10cd6051a026c267015501166bf8023008701940358059143a110c1f6883b2b96291c3d48111106253f2006c4a100ca01ac02c800d143900de5369437193d0036aaf800d14660704504402381da0384000802308ba016407380ff006e174402f80a30806019407889d112c60cac06b4023800201dc01b80eb01c2039c07f805f08060194035805901aa03fc2e881f30146128c201804d00463ad46c690071f2a098412b8209041a081c0ff80dd1ff240848d4819d0a1a3ffc021814b00a2087a011c0ff0ba202fc4e88963008a01549238023284200e2011c575281a008c06e404593a201144a4800281db00dc07580e101ce03fc02f840300b20356060811f2c760ab489e87fb2c9901de01b840301c2017c05180e702ae0354001806500ee27448f1805901fe17444dc81b70806038403280e700be028c075803702ae035403b896300b203fc2e8909901da047c304925c81db03b477e40d590ca00e42a096352016404c0b08eb280ef403c809814f1d65011622e8388806f000407380eb01c203fc02f80a300ca016401b8045009f363c0bc9154808b11741e287e9007223f402740378742100c8d39339006e27444b191eb031900de0ab8403267201148ab8009006e22840798077201e3acc7b0813b01a901de370807681e7404c3708fb6808b03fc0799013008a405a079c0ff01e64064022901e81e704c475980451d6d03ae07080e701fe016400080950806019400080e10a0a02fc3a6805f0146016407380ff0ba203ac060902481e33ad480a80f10262053c4329029202103c6806901502c23ad2076c14f21d9039e02c806b01c2017c07880e7056a504405184a32c8a37ec16b87a901da20c409a40f181e2017c079843305ae5712079c0e110fe0002078c40301c2000402f80a300ca03c428280bf01223e2427b8d0e81e3017c07580a300d601645a482b1104d03b6035805900022c945fc82b10a0a2f8443191e481d7349c02f40e7803e495ca08405f81c2017c07f80e700b201ac9da8c5881cf01ac0328a6d00b2287407f8087824e007a02fc0e1080601940358001012210ec07380eb14da017c5398505017e0e0c7c884f71f11017e0358065148e057452c84a100b2287415880870b2200043ac843b12a630fc3d287ab0c7a1f6c9a6828101da282408e810900bd03b6379806500d6016450e81c104b628cc16a816b0bba05ea075c06501c2016400082a7226a229c3d387fd2b36286c522964d0a0a295a073c43b00ca016407391350f5e22bc076865f062603ac13b8a2b021207da076c2f114aa201c50d40eb8876019432f831303e2070450b40e780ca01ac02c8a6d143a291c8d8801e810f000424987591b76462431e82a1010d0396049800081c743e48528efd0262059488540e181c201ac0328d7f14dd0386693805900d62d1415880fc81bf01cc7088b7880b7016c00040db99362d142d08c82819f1edc571406980d2033a06cc64717dd035e03c909c819f36cc2bb40b3943a02cc53640a782c2057c86c40799dae0584849406989d213743408cc680cb03c4000402d9d223d0c7a9802d1e7901265ad935119c1007624d80a700d10016152816b0bba1bcc16395050ff61ff489c87e113ee1f64394801d051214e402480f925ce1ddc3e487cb0c5e499403c800500ca078c3938185021a165442e40c180d6016400f80131686167c10281b681770004049811722a902b67a2910b075e43da02ec05d1e05025e779866f1df9012e00084cb0992033c12b8255015a00e405d8541009618142be8511012e035c0608f0121fa4374016911481af034c6f3409788ee11cc9ba8096819f000426584c9092211cc23a90290652148c81f95fd0006095c12a80cb06324b3c9a140cb9fca03060b3843e815b11cc23a80ac809711cc23a804b0a2e03ac21340ada45e109a055c0bf201102a63a384911b62170c12381a8812b12446c78d8b085e173202dc4a900b5024e0fe8d8e811f129c22c904c81171a1419f9583124e17e4897408395ae321415a801a80f73cfc74581391e8101d62c180d70a6a068c2f14073854e01b40db82af0cf22d7c5fd807b162d01b69268897021e2882035c0f30001018e01c80370195017677a83af1d1d016e945861b1b1d00be22b872e8037034c0308d708033059c09486291df500362ac867104f6110c13c86b903161f7c44e400ba2aa363c2eb956e800f168405481690f0900066bf800b0002079402d800700b2003400d83c70ba2017400c82a306f20abc16c81c303a60adc20f8253048200bc0be84b304ea101432685590e061a7443e88ad01f60d8a017c01b028217749c988b5114a1c0c31e89e5248a42e200cc05900b6001c00683c700320e3400f841f02d60c1a011d32300e5006602c805b000e00341e382b302ed003602d800700b2075c0e3801f06120a8c04a80ac8003016c02c800d0002006404a802306120a8c18a85a7109601b4055402380b200340008019012a016c00380230036071c1db9357238a00bc03185a705ca1014a2c808f01160d8a031c05900b6)) (q (ReplayFast.packedGroup 6 0x9e011809100d600240138f191d4e3d647ea8fb9005200fc1368267064205640a4821d1fbe3ea4334852f2765009e0178166804700bc01981c1004606dc0048033029200140b3806500b2003404b89b9205257f4195903f015a095493081310179003698e819f007100260068055000200240138457008600ce032806b00b2013402882a70035009e00680090002116422b8091004e070401b402d9f563d6c78d8e751fd1009e035857f04da3eec7db81311d3d003602d8009800213340008059004e00342e884930d02115c22c819f00d600cc0048067008e106c20e802d04da099c87a8159006a4d32016c0470b22045408c820d0b12105c01e8d750262017a006c0270012019c000845908ae10cc03581d5038e189c312826b04da012c0f2804727f6106c20e930f04a20a4420b8589020207940ea81c70c4a011c98782510586189c02c85d30a3a003486a8ef902da440a006c319000a003415381c90262058486f402780d2002402a800108ae1334013802d21c60ebc86a4069800201540db845900ce01ac0ea845704da071c032805900d2154c8ed918b010632d403982a705de12e440080610faa23840aa4069800201540db806b03aa019422c8457097212ec0308129099a3c1a004c0550002115c035902926720cac194800909ba01a40db81d5038e050c25c84cd063101a60008457263a40fc814800108ae13347ee806902623c6c1d78fe680d33a141d78eaa80cf0154000845908ae019c81495fd207e0cac194931d0012137428f806903263edc0988e89075e3b5a034c1b703aa071c0a18235000a2b0c3238fc080cf000422b806880ab000422b806b0c0a015406e806700e2181402a803680e30594000902900d3133476e909502c24282033c00108b201ac302805501ba0524002845702421334783910302c2437c0588fea80bf3f2c0b08fd680ab1814000845908ae07042bf805500ce000422c800508ae048430281c10afe017c8814067800211640028457024218140e0857f00d600cc057805f1cd242dc135826d0096012425c405f899a000202ac00108ae0152028c899142501365a18add0562006a022c605005e000402881c1009a15fc0228055899a01840088f0680a31814032806b01ba00dc0a4801d14cd0136302806b005e00cc00081c10afe011403080111a6e019c24880499b16104a022c06500d60074504402f805e000200ec0010c0a0074017c45728720cfc01785150382138a00ec00502ce0114000806b00b2012400f801d15ae2cf40e082b12b962b045d187a5185244e49c98c870e8e3aea00ec605009a40a40cf80b900390136057812102ea133488140498026059c090864308190116002800109221814035803725e220243cb81c104fe175c0908591019d001603580590002001456f8b4503aa070464d8bab008a20bc0498c82808b01ac64d8001008a1d1c0358c9b00b2021c5a2404580b201ac5a2806514de002c64680011d7630c405082b1105e598c05a8c82800b001444c8065142a07545504005808a0124026805103820012028cad101d22c42002c049000901360248065142a0704002404980ca01640248899145101260248c41008a019409296468093012400084ab0df2181402c84930e8e0a1c687845702661a0c94a806910c2411c1e6804680930114302800b00ca01640008aff15262d9462a81c1178e36bc2188cf518261d1c011804c808b002c0328059008a2bfc5498b6503822f1c4b08cf700a201940058a93059201645b280010152458c666404580aa00040028ebb0e8e001403289f30c0a01640008095008900160328059009228fc51480051551012602c8049163e25845bd40498002181404982f70ff644e403289f30c0a458c024405580ca016400081c1142a2adc16495050ff61ff489c882100aa2c449c885d7287213f48fa8af50726168405780270765015602c81c1156e019450a80011d761d1c6d78b0e80a336bc67a404d800212a402c8493057a1a0a024ca89177e06dc9c98ce2808b0a9c17a87fd114a01148b18049036d011606f8b7280870704011403780b20004049809d0129008e000805901ca02ec04a400f801601ac6458059167e003c3d788af100e02ec00f400f801601ac6458ba500b22cfc4178c7c801b0754035800100b22abc0e38abb02d6016c56b830726ca16448c5801e801735fc00680a3001601ac011953b0f661e9c00740238046003400581c7000201ac02c88bf006e2d22011c00b00b6008a01bc0a303d219fc9504023804610cc006800b038e01ac02c80010146128c01b82d32a361ecc3d380810ea2412c33594ba806f2c545d782b1028e1d44a224023801a028ca9d87b30f4e002c035800f8046003c00b801f001a0b5c1ed4023a86e0032007c06b00b2016c3a9400d8016016c02c806b00ca287400581c7146605ac0068a730de6128421d83ed14ce2874aa283070f4a1ea43fa8831074e0fea006c00100ca01ac02c8a1d0876572c3d4879f106205c42828a6f001e010c00f400b8016008c0358d7f003e0ad4235400b8046019403580591afe01140058a731692028c480400b800200340358065004635fc0228037088619c4028800b14660b54357807106360e4c3f4400d80d601940118d7f008a00dc02c804d001a0146a1b8022809b29cc5a48c870b42) (q (ReplayFast.packedGroup 6 0x30aa001c00b1afe0024035805900062cfcae5800519161ebc457800b00b200240358b3f0002201c43f801e800b002c02c800900d62cfc0e38017174a007c0b5805b07b231f2001c009001601ac02c8003000e32340028b6500c20a940698d70800f000c0b38009001601ac02c8d7f167e572c15887a900361dec56c81d50382322c007812101b21aea001c009001601940358003191a226454940038006003403580650016002400e80111afe071c004800b00ca01ac02c800114d22cfc64595cb037e0ac43d28bef158254bc615801f0dee343c15e8c91000e13f463e401180d6000406e861f0c523472006c14903aa0704004800b00d60164000800d002a0062001c0010012002c032806b00b2004400181d50382004c00ccb3f19162e944178846802b002400580650025000e0008011000600e4004800b00ca01ac02c8e770032005475e801d941e226456c4015802a113c00240158002000c008801900b200e473b801480334c3c0d88d1c802b0c64008c059007200340a48e770012002c03580111d7a113c00c4011800200342638149000600e4004800b00ca01ac98792b100ae071c0d881ab035e54748aa963900fa0f54246839d002a004400ccd7f1919004602c81491cee0024032844f00210056001854f256200e44e8832700c612f4062826d0476046c3b34011804a0ce40f5829f0022473c1198245016d004692392e901a202340a88ed2801b0014004800b00ca01ac00681d503820044009c8e92c8d0046004800b00d601640008b3f19162e94417936518fa007c3a380e4801b35fc56c40098002002400680ef003a004c004800d128600440048001001a03bc03580591afe007c00a85a7126d00569b28b4480270024000800d0026005430f8d1c802b0024009803900060ca428f8015084a00e481f80d3017a3c040988fde802b003400980090072000c0ea81c7261e40fc02c8e770632032a009c00d03aa071c00080090c52000c9878059007239dc3108763002216440098061002a032475e8019025e3b2402e8f0503462efa009c00d03aa071c00080090c52000c98786210ec6181402c800502ce00c401080230262004c74b40239ef201d483d402180064c3c01c8e7700f641cc0208f750346060c556401180120004253800d038e075402c8011099e14a431386210c5200e40018e77261e01fc002943902ce0082008c0090002003426580110c363472009ce8d1cea3b1a008c009002243e477e85af0262029c814910a802316bc069400d80b2003400e85d10012000401180110c6e00e4009857f029200cc6bf80c0802700040048011007218dc02c800d003a1744009802300a61b74362802700fa45641a484212376048c12680af00f2019402c84150182047c44380e91899009e0008011001200e400986c50dba014c31b800d003a008c253842b013201642e880d700ca01ac02c84150182047c06193b524ba1c8c3e04011801200042538027090a12341cf839d00520044017808b2309004602c80090002009c242848d073e0e7401481c11cee003400e8023094e0194035802d082a030408182f7002201843fd88011cda1f5408f815300a618044cc812b0afe344a016c009004e1214246839f073a00a40e08059001a00742e88023005a00440308efd1dee3c0c09e85371ddd00b60048001004e1214246839f073a00a40e08059001a00742e880130046129c0328033006a0f3429b814d1386042c0898257012200b47f6860b1fb100d602984a7011e109c066800280530164006801d0ba20024009802300ca01ac06e84e302fe052419f8029006600d4071909d02be3b5a01ac05304c2096c16082eb090d00ce01980048053003400e833f133a00240008023094e01940358059082a03049da8d570ff639b408f805309ae00140b3812102ea01b47a2818320a9009e004800100b2003400e85d10026008c03591f524360cfc4ce80270ece34ec30080dd029200140198167024205d40608f4520aa060c03940278002486c19f80d300a60004004921b067e47d4006801d004e49141944027933a01642e881c1036214dc75e81030043442c87c81311df90076000805909220e5c02783c2801b004c011800900021bdc2498759001a007401b8d8b1012012404281670242392200ec001001a004c3ac84930dee008c035800502920374404814900c200442bf8d3700910036006801d004e003400e80650002004c3a38028803b35fc011805900d601942c8800100261d6400480db0166113c04b802f00c20072006c021001a009e00080130eb20114011400d8002004c3ac800900b2003400080130eb2008c004802f01a6009a010c00100261d64011800900ca01ac17b88010efa0084017803309760224002403382ce048485280b9221500a62f8964680430004009875900b20024006c02f0019004e01180090002129c69480290926019403580590ba2004c00f80331e16445406390bd204a3fc4983919f256e41848438f0b029600848834033854e0d3420a401380b2019403580130ff2221c20a4029801226f4000401380261fe2013c0af21f1008e011805300d6009c64f8059168601945368029003e00043e884f9036d00a600484390001009e15380650046014c00080a5069a2a943dd8aa28047008c178806500d6009c64d803b1541) (ReplayFast.packedGroup 3 0x6bf800b001201ac02c8001167e000c0ea81c7000a2b645d28c8d037e05ac02d8bef18fa0c1c2c885a7003e1d748c5400380160164004806b167e572c3d788af0f521dec3d587db0f4a0ac40328a69000610cc0008c8b000e32343508ac1262235c4615801f001a1d1c6d882e30cd6041406c86b6801b29a404f809b227244f41588977192250249c984fd18fa1684037802a800f002c02c800900d62cfcae587a5227a0ac40328a690006000422e8007192251b4615800d0382006c56c400d991603745d2825b02d617746cc4007800600040058059001201ac59f82b100ca29a42198505126a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35299 : (runProg 6 (evenMask 217) (s35299,get4 s35299 0) p35299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h42 h64 h72 h76 h80 h88 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35299 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R (R Z7345 u28 28) u104 104),(R u1 Z8 1)⟩,⟨Z1341,Z4732,Z1341,Z1341⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u46 46),Z5615,(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R u42 (R Z2162 u10 10) 42) u46 46)⟩,⟨(R u103 Z2833 103),Z6547,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,Z7618,(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),Z5276,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z5721,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3023,(R Z6708 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4271,(R Z7804 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1647 88),Z5406,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2525 49),Z5866,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3176,(R (R Z6868 u64 64) u68 68),Z3176,Z3176⟩⟩,⟨⟨Z1095,Z4535,Z1095,Z1095⟩,⟨Z1847,Z5510,Z1847,Z1847⟩,⟨Z2680,(R Z6214 u10 10),Z2680,Z2680⟩,⟨Z3339,(R Z7165 u71 71),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z7389,(R u65 Z31 65)⟩,⟨Z1375,Z5213,Z1375,Z1375⟩,⟨Z2230,Z5648,Z2230,Z2230⟩,⟨(R u88 Z2875 88),Z6576,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u12 Z518 12),Z3868,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u12 Z518 12)⟩,⟨Z1500,Z5307,Z1500,Z1500⟩,⟨(R u45 Z2394 45),Z5750,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3046,(R (R Z6754 u10 10) u68 68),Z3046,Z3046⟩⟩,⟨⟨Z930,Z4332,Z7835,Z930⟩,⟨Z1735,Z5429,Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R (R Z5986 u28 28) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3211,(R Z6946 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z1161,Z4568,Z1161,Z1161⟩,⟨Z1924,Z5532,Z1924,Z1924⟩,⟨Z2750,Z6378,Z2750,Z2750⟩,⟨Z3436,(R Z7211 u10 10),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R Z7530 u64 64),(R u1 Z90 1)⟩,⟨Z1402,Z5233,Z1402,Z1402⟩,⟨(R u12 Z2251 12),Z5670,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2953,(R Z6620 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R Z562 u76 76),Z4195,(R (R Z7731 u28 28) u64 64),(R Z562 u76 76)⟩,⟨(R Z1552 u78 78),Z5342,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5785,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3081,(R (R Z6805 u64 64) u68 68),Z3081,Z3081⟩⟩,⟨⟨Z984,Z4402,Z984,Z984⟩,⟨(R u103 Z1797 103),Z5459,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2604 113),(R Z6016 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3263,(R (R Z7010 u70 70) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4602,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z1971 u104 104),Z5557,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2775,Z6426,Z2775,Z2775⟩,⟨Z3491,(R (R Z7245 u10 10) u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3773,(R Z7560 u64 64),(R u12 Z161 12)⟩,⟨Z1454,Z5256,Z1454,Z1454⟩,⟨(R (R Z2291 u76 76) u106 106),Z5701,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2994,Z6654,Z2994,Z2994⟩⟩,⟨⟨Z724,Z4234,Z7761,Z724⟩,⟨(R u93 Z1591 93),Z5371,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),Z5814,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3098,(R (R Z6840 u68 68) u104 104),Z3098,Z3098⟩⟩,⟨⟨(R u88 Z1028 88),Z4470,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1827,Z5494,Z1827,Z1827⟩,⟨Z2650,(R Z6120 u71 71),Z2650,Z2650⟩,⟨Z3306,(R Z7061 u71 71),Z3306,Z3306⟩⟩,⟨⟨(R u29 Z1267 29),Z4694,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2047,Z5587,Z2047,Z2047⟩,⟨Z2805,(R Z6514 u28 28),Z2805,Z2805⟩,⟨Z3536,(R Z7273 u10 10),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R (R Z7352 u28 28) u64 64),(R u65 Z19 65)⟩,⟨Z1347,Z5197,Z1347,Z1347⟩,⟨Z2199,Z5622,Z2199,Z2199⟩,⟨Z2843,Z6559,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),Z3852,(R Z7629 u64 64),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),Z5282,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z5738,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3030,(R (R (R Z6720 u28 28) u68 68) u70 70),Z3030,Z3030⟩⟩,⟨⟨Z894,Z4290,(R (R Z7817 u64 64) u104 104),Z894⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5410,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2529 49),Z5871,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6876 u68 68),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z1118 u24 24),Z4542,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5517,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2713 113),Z6267,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3353,(R (R Z7177 u10 10) u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R Z7493 u104 104),(R u1 Z36 1)⟩,⟨(R Z1381 u28 28),Z5219,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2237,Z5654,Z2237,Z2237⟩,⟨(R u88 Z2884 88),Z6591,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z524,Z3876,(R Z7715 u28 28),Z524⟩,⟨(R u29 Z1504 29),Z5311,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5756,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3050,(R (R Z6758 u10 10) u68 68),Z3050,Z3050⟩⟩,⟨⟨Z934,Z4352,Z7846,Z934⟩,⟨(R Z1759 u106 106),Z5438,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2576 49),(R Z5994 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3233 u64 64),(R (R Z6960 u28 28) u70 70),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z1172 u24 24),Z4575,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1931,Z5538,Z1931,Z1931⟩,⟨Z2756,Z6386,Z2756,Z2756⟩,⟨Z3454,(R Z7220 u10 10),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R Z7540 u104 104),(R u1 Z100 1)⟩,⟨Z1408,Z5237,Z1408,Z1408⟩,⟨(R u42 (R u12 Z2255 12) 42),Z5676,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R u42 Z2963 42),Z6630,(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z4206,Z7735,(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,⟨(R u29 Z1556 29),Z5353,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2474 80),Z5802,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3085,(R Z6812 u68 68),Z3085,Z3085⟩⟩,⟨⟨Z989,Z4414,Z989,Z989⟩,⟨(R u103 Z1809 103),Z5463,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),(R Z6024 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3294,(R Z7018 u70 70),Z3294,Z3294⟩⟩,⟨⟨(R u88 Z1238 88),Z4610,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z1975 u70 70),Z5575,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2780,Z6434,Z2780,Z2780⟩,⟨Z3500,(R (R Z7249 u10 10) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3795,(R Z7582 u28 28),(R u14 Z256 14)⟩,⟨(R Z1463 u76 76),Z5262,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2302 45),Z5705,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2998 u106 106),(R Z6670 u64 64),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u80 Z756 80),Z4243,(R (R Z7775 u64 64) u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1595 93),Z5377,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),Z5854,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3102,(R (R Z6848 u68 68) u104 104),Z3102,Z3102⟩⟩,⟨⟨Z1042,Z4496,Z1042,Z1042⟩,⟨Z1831,Z5498,Z1831,Z1831⟩,⟨Z2662,(R (R Z6167 u64 64) u71 71),Z2662,Z2662⟩,⟨Z3313,(R (R Z7094 u64 64) u71 71),Z3313,Z3313⟩⟩,⟨⟨(R u93 Z1287 93),Z4700,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2056 u8 8),Z5596,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u103 Z2816 103),(R Z6524 u28 28),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3570,(R Z7279 u10 10),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7364,(R u65 Z23 65)⟩,⟨Z1354,Z5203,Z1354,Z1354⟩,⟨Z2212,Z5639,Z2212,Z2212⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6566 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3857,(R Z7690 u28 28),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1492 93),Z5299,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z5742,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3034,(R (R (R Z6730 u64 64) u68 68) u70 70),Z3034,Z3034⟩⟩,⟨⟨Z907,Z4306,Z7823,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5416,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z5958 u68 68) u71 71),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3199,(R (R Z6896 u70 70) u71 71),Z3199,Z3199⟩⟩,⟨⟨(R u88 Z1125 88),Z4549,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5521,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2734,(R Z6292 u64 64),Z2734,Z2734⟩,⟨Z3380,(R Z7181 u10 10),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7512 u28 28),(R u1 Z42 1)⟩,⟨(R Z1385 u28 28),Z5223,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2241,Z5660,Z2241,Z2241⟩,⟨(R u113 Z2921 113),(R Z6600 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,Z3880,(R Z7719 u28 28),Z554⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5318,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2421 109),Z5774,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3055,(R (R Z6768 u28 28) u68 68),Z3055,Z3055⟩⟩,⟨⟨Z957,Z4362,Z957,Z957⟩,⟨(R Z1763 u106 106),Z5448,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2586 49),(R (R Z6000 u68 68) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3242,(R (R (R Z6984 u28 28) u70 70) u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u88 Z1181 88),Z4582,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1943,Z5542,Z1943,Z1943⟩,⟨Z2764,(R Z6398 u64 64),Z2764,Z2764⟩,⟨Z3460,(R (R Z7226 u10 10) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R Z7544 u104 104),(R u1 Z104 1)⟩,⟨Z1412,Z5243,Z1412,Z1412⟩,⟨(R u12 Z2260 12),Z5693,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2973,Z6638,Z2973,Z2973⟩⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),Z4212,(R Z7745 u104 104),(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28)⟩,⟨(R u29 Z1566 29),Z5360,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z5806,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3089,(R (R (R Z6831 u28 28) u68 68) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z1005,Z4420,Z1005,Z1005⟩,⟨Z1819,Z5469,Z1819,Z1819⟩,⟨Z2626,(R (R Z6060 u28 28) u70 70),Z2626,Z2626⟩,⟨Z3298,(R Z7029 u70 70),Z3298,Z3298⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z4620,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),Z5579,(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,⟨Z2784,(R Z6446 u64 64),Z2784,Z2784⟩,⟨Z3506,(R (R Z7257 u10 10) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3801,(R Z7596 u64 64),(R Z270 u8 8)⟩,⟨(R u29 Z1469 29),Z5266,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5711,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3005,Z6680,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4248,(R Z7781 u64 64),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5384,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2516 113),Z5858,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6855 u64 64) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u29 Z1056 29),Z4516,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1835,Z5502,Z1835,Z1835⟩,⟨Z2671,(R (R Z6190 u10 10) u28 28),Z2671,Z2671⟩,⟨Z3317,(R (R Z7129 u71 71) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z1304,Z4707,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z5603,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2822,Z6534,Z2822,Z2822⟩,⟨Z3589,(R (R Z7286 u10 10) u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,Z7377,(R u65 Z27 65)⟩,⟨Z1358,Z5208,Z1358,Z1358⟩,⟨Z2220,Z5643,Z2220,Z2220⟩,⟨Z2868,(R Z6571 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z512,Z3861,(R (R Z7705 u28 28) u104 104),Z512⟩,⟨(R u93 Z1496 93),Z5303,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z5746,Z2382,Z2382⟩,⟨Z3042,(R (R Z6742 u68 68) u71 71),Z3042,Z3042⟩⟩,⟨⟨Z926,Z4318,Z7828,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5425,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R Z5974 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3206,(R (R Z6910 u10 10) u70 70),Z3206,Z3206⟩⟩,⟨⟨(R u88 Z1136 88),Z4555,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1905 109),Z5528,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,(R Z6360 u28 28),Z2743,Z2743⟩,⟨Z3388,(R Z7202 u10 10),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7517 u28 28),(R u65 Z71 65)⟩,⟨Z1394,Z5229,Z1394,Z1394⟩,⟨(R u42 Z2245 42),Z5666,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u113 Z2939 113),(R Z6608 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z558,Z3884,(R Z7723 u28 28),Z558⟩,⟨(R u93 Z1530 93),Z5325,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z5780,Z2435,Z2435⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6795 u28 28) u68 68),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z967,Z4380,Z967,Z967⟩,⟨(R Z1787 u39 39),Z5453,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),(R Z6008 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3258,(R (R (R Z6991 u28 28) u64 64) u70 70),Z3258,Z3258⟩⟩,⟨⟨(R u88 Z1229 88),Z4588,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1949 u46 46),Z5553,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2771,Z6412,Z2771,Z2771⟩,⟨Z3465,(R (R Z7241 u10 10) u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3763,(R Z7551 u64 64),(R u12 Z149 12)⟩,⟨Z1446,Z5247,Z1446,Z1446⟩,⟨Z2274,Z5697,Z2274,Z2274⟩,⟨Z2985,Z6648,Z2985,Z2985⟩⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),Z4219,Z7749,(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1580 93),Z5367,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z5810,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3094,(R (R Z6836 u28 28) u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u88 Z1020 88),Z4446,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1823,Z5476,Z1823,Z1823⟩,⟨Z2646,(R (R Z6072 u70 70) u104 104),Z2646,Z2646⟩,⟨Z3302,(R (R Z7046 u10 10) u71 71),Z3302,Z3302⟩⟩,⟨⟨(R u88 Z1249 88),Z4684,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u103 (R Z2029 u71 71) 103),Z5583,(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨Z2791,(R (R Z6504 u28 28) u104 104),Z2791,Z2791⟩,⟨Z3528,(R (R Z7267 u10 10) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z3825,(R (R Z7611 u64 64) u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1474 29),Z5272,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z5715,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3012,(R Z6688 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4254,(R Z7798 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5389,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2521 113),Z5862,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u93 Z1077 93),Z4530,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1839,Z5506,Z1839,Z1839⟩,⟨Z2676,(R Z6206 u10 10),Z2676,Z2676⟩,⟨Z3325,(R Z7152 u71 71),Z3325,Z3325⟩⟩,⟨⟨(R (R Z1330 u10 10) u28 28),Z4720,(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,⟨(R (R u42 Z2157 42) u46 46),Z5607,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u103 Z2829 103),(R Z6540 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3613,Z7315,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3618,(R Z7346 u28 28),(R u1 Z11 1)⟩,⟨Z1342,Z5193,Z1342,Z1342⟩,⟨Z2189,Z5619,Z2189,Z2189⟩,⟨Z2835,Z6548,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z440 65),Z3843,(R Z7622 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),Z5279,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z5722,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3026,(R Z6712 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4274,(R (R Z7807 u64 64) u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5407,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2526 49),Z5867,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6869 u68 68),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z1114,Z4536,Z1114,Z1114⟩,⟨Z1852,Z5512,Z1852,Z1852⟩,⟨(R u49 Z2682 49),(R Z6218 u10 10),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3341,(R (R Z7166 u64 64) u71 71),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7390,(R u65 Z32 65)⟩,⟨Z1376,Z5216,Z1376,Z1376⟩,⟨Z2233,Z5650,Z2233,Z2233⟩,⟨Z2877,Z6579,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z519 12),Z3873,(R Z7712 u28 28),(R u12 Z519 12)⟩,⟨(R u29 Z1501 29),Z5308,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z5751,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3047,(R (R Z6755 u10 10) u68 68),Z3047,Z3047⟩⟩,⟨⟨Z931,Z4334,(R Z7836 u64 64),Z931⟩,⟨Z1750,Z5430,Z1750,Z1750⟩,⟨(R u113 Z2558 113),(R (R Z5988 u28 28) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3228,(R (R Z6951 u70 70) u104 104),Z3228,Z3228⟩⟩,⟨⟨Z1167,Z4569,Z1167,Z1167⟩,⟨Z1925,Z5533,Z1925,Z1925⟩,⟨Z2751,Z6380,Z2751,Z2751⟩,⟨Z3439,(R (R Z7214 u10 10) u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R Z7531 u104 104),(R u1 Z91 1)⟩,⟨Z1403,Z5234,Z1403,Z1403⟩,⟨(R u12 Z2252 12),Z5671,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u42 Z2958 42),(R Z6624 u104 104),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R Z563 u76 76),Z4200,(R (R Z7732 u28 28) u64 64),(R Z563 u76 76)⟩,⟨Z1553,Z5343,Z1553,Z1553⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z5786,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3082,(R (R Z6807 u28 28) u68 68),Z3082,Z3082⟩⟩,⟨⟨Z985,Z4403,Z985,Z985⟩,⟨(R u103 Z1798 103),Z5460,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2605 113),(R Z6018 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3291,(R (R (R Z7015 u64 64) u70 70) u104 104),Z3291,Z3291⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z4603,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5558,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2777,Z6428,Z2777,Z2777⟩,⟨Z3493,(R (R Z7246 u10 10) u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3774,(R Z7563 u64 64),(R Z164 u8 8)⟩,⟨Z1457,Z5257,Z1457,Z1457⟩,⟨(R (R Z2292 u76 76) u106 106),Z5702,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z2995 u106 106),Z6656,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4235,(R Z7762 u64 64),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),Z5372,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z5815,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3099,(R Z6841 u68 68),Z3099,Z3099⟩⟩,⟨⟨Z1030,Z4490,Z1030,Z1030⟩,⟨Z1828,Z5495,Z1828,Z1828⟩,⟨Z2651,(R (R Z6128 u28 28) u71 71),Z2651,Z2651⟩,⟨Z3307,(R Z7082 u71 71),Z3307,Z3307⟩⟩,⟨⟨Z1278,Z4695,Z1278,Z1278⟩,⟨(R (R Z2052 u8 8) u39 39),Z5589,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2810 u39 39),(R Z6516 u28 28),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3540,(R Z7274 u10 10),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7355,(R u65 Z20 65)⟩,⟨Z1348,Z5198,Z1348,Z1348⟩,⟨Z2209,Z5623,Z2209,Z2209⟩,⟨Z2846,Z6560,Z2846,Z2846⟩⟩,⟨⟨Z455,Z3854,(R Z7631 u64 64),Z455⟩,⟨(R u93 Z1489 93),Z5283,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z5739,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3031,(R (R (R Z6723 u68 68) u70 70) u104 104),Z3031,Z3031⟩⟩,⟨⟨Z896,Z4294,Z7818,Z896⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5411,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z5872,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3195,(R (R Z6877 u64 64) u68 68),Z3195,Z3195⟩⟩,⟨⟨(R Z1119 u24 24),Z4543,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5518,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2719 113),Z6274,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3357,(R Z7178 u10 10),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,Z7494,(R u1 Z38 1)⟩,⟨(R Z1382 u28 28),Z5220,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2238,Z5657,Z2238,Z2238⟩,⟨(R Z2887 u104 104),Z6595,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z531,Z3877,(R Z7716 u28 28),Z531⟩,⟨(R u29 Z1505 29),Z5312,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z5757,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3051,(R (R Z6759 u10 10) u68 68),Z3051,Z3051⟩⟩,⟨⟨Z936,Z4354,(R Z7847 u64 64),Z936⟩,⟨(R Z1760 u106 106),Z5441,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2577 49),(R Z5995 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3234 u64 64),(R Z6966 u70 70),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u88 Z1175 88),Z4576,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1936,Z5539,Z1936,Z1936⟩,⟨Z2757,Z6388,Z2757,Z2757⟩,⟨Z3455,(R Z7221 u10 10),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,(R Z7541 u104 104),(R u1 Z101 1)⟩,⟨Z1409,Z5238,Z1409,Z1409⟩,⟨(R u42 Z2256 42),Z5677,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z2964,Z6631,Z2964,Z2964⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),Z4207,(R Z7740 u64 64),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R u29 Z1557 29),Z5354,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2477 80),Z5803,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3086,(R Z6813 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z992,Z4415,Z992,Z992⟩,⟨(R u103 Z1810 103),Z5464,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2615 113),(R (R Z6026 u64 64) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3295,(R (R Z7021 u64 64) u70 70),Z3295,Z3295⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z4612,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5576,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2781,Z6436,Z2781,Z2781⟩,⟨Z3501,(R Z7251 u10 10),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z257,Z3797,(R Z7583 u28 28),Z257⟩,⟨(R Z1464 u76 76),Z5263,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2303 45),Z5706,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2999,(R Z6672 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z757 80),Z4244,Z7776,(R u80 Z757 80)⟩,⟨Z1604,Z5379,Z1604,Z1604⟩,⟨(R u113 Z2513 113),Z5855,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3103,(R Z6849 u68 68),Z3103,Z3103⟩⟩,⟨⟨(R u29 Z1044 29),Z4513,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z5499,Z1832,Z1832⟩,⟨Z2665,(R (R Z6168 u64 64) u71 71),Z2665,Z2665⟩,⟨Z3314,(R Z7101 u71 71),Z3314,Z3314⟩⟩,⟨⟨(R u93 Z1292 93),Z4703,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z5598,Z2083,Z2083⟩,⟨Z2818,(R Z6528 u28 28),Z2818,Z2818⟩,⟨Z3572,(R (R Z7282 u10 10) u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7370 u104 104),(R u65 Z24 65)⟩,⟨Z1355,Z5204,Z1355,Z1355⟩,⟨Z2213,Z5640,Z2213,Z2213⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6567 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3858,(R Z7692 u28 28),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1493 93),Z5300,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z5743,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3035,(R (R Z6734 u68 68) u71 71),Z3035,Z3035⟩⟩,⟨⟨Z908,Z4310,Z7825,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5419,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z5960 u68 68) u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3201,(R (R Z6901 u10 10) u70 70),Z3201,Z3201⟩⟩,⟨⟨Z1128,Z4550,Z1128,Z1128⟩,⟨Z1871,Z5523,Z1871,Z1871⟩,⟨Z2737,Z6350,Z2737,Z2737⟩,⟨Z3382,(R Z7182 u10 10),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R (R Z7514 u28 28) u104 104),(R u1 Z45 1)⟩,⟨Z1388,Z5224,Z1388,Z1388⟩,⟨Z2242,Z5661,Z2242,Z2242⟩,⟨(R u113 Z2927 113),(R Z6602 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,Z3881,(R Z7720 u28 28),Z555⟩,⟨(R u29 Z1509 29),Z5322,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5776,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3060,(R Z6772 u68 68),Z3060,Z3060⟩⟩,⟨⟨Z959,Z4366,Z959,Z959⟩,⟨Z1765,Z5449,Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R Z6002 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3244,(R (R Z6985 u28 28) u70 70),Z3244,Z3244⟩⟩,⟨⟨(R u88 Z1183 88),Z4583,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1945 u46 46),Z5546,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2768,(R Z6400 u64 64),Z2768,Z2768⟩,⟨Z3462,(R (R Z7238 u10 10) u28 28),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R (R Z7545 u64 64) u104 104),(R u65 Z128 65)⟩,⟨Z1440,Z5244,Z1440,Z1440⟩,⟨(R u12 Z2261 12),Z5694,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2976,Z6639,Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4214,(R Z7746 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z5361,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2492 49),Z5807,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3091,(R (R Z6832 u28 28) u68 68),Z3091,Z3091⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4426,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1820,Z5471,Z1820,Z1820⟩,⟨Z2628,(R Z6062 u70 70),Z2628,Z2628⟩,⟨Z3299,(R (R Z7030 u64 64) u70 70),Z3299,Z3299⟩⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z4675,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),Z5580,(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,⟨Z2785,(R Z6448 u64 64),Z2785,Z2785⟩,⟨Z3510,(R Z7258 u10 10),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z314,Z3811,(R Z7605 u104 104),Z314⟩,⟨(R u29 Z1470 29),Z5267,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z5712,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3006,Z6682,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4250,(R Z7786 u64 64),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5385,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2517 113),Z5859,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6856 u68 68) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u29 Z1057 29),Z4518,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1836,Z5503,Z1836,Z1836⟩,⟨Z2672,(R (R Z6192 u10 10) u28 28),Z2672,Z2672⟩,⟨Z3319,(R (R Z7136 u64 64) u71 71),Z3319,Z3319⟩⟩,⟨⟨Z1307,Z4708,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z5604,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2823 103),Z6535,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3591,(R (R Z7291 u10 10) u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3653,Z7378,(R u65 Z28 65)⟩,⟨Z1359,Z5209,Z1359,Z1359⟩,⟨Z2223,Z5644,Z2223,Z2223⟩,⟨(R u88 Z2870 88),(R Z6572 u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u12 Z513 12),Z3862,(R (R Z7706 u28 28) u104 104),(R u12 Z513 12)⟩,⟨(R u93 Z1497 93),Z5304,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z5747,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3043,(R (R (R Z6747 u64 64) u68 68) u71 71),Z3043,Z3043⟩⟩,⟨⟨Z927,Z4323,(R Z7829 u64 64),Z927⟩,⟨Z1712,Z5426,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z5976 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3207,(R (R Z6911 u10 10) u70 70),Z3207,Z3207⟩⟩,⟨⟨(R Z1146 u70 70),Z4556,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z1906 109),Z5529,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2747,Z6368,Z2747,Z2747⟩,⟨Z3432,(R (R Z7204 u10 10) u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3718,(R Z7519 u28 28),(R (R Z87 u68 68) u70 70)⟩,⟨Z1395,Z5230,Z1395,Z1395⟩,⟨(R u42 (R u12 Z2246 12) 42),Z5667,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨Z2942,(R Z6610 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z559 u76 76),Z3885,(R Z7725 u28 28),(R Z559 u76 76)⟩,⟨(R u93 Z1531 93),Z5329,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z5781,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z6798 u68 68) u104 104),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z971,Z4384,Z971,Z971⟩,⟨(R Z1788 u39 39),Z5454,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6010 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3259,(R Z6994 u70 70),Z3259,Z3259⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z4599,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R Z1950 u46 46),Z5554,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2772,Z6416,Z2772,Z2772⟩,⟨Z3467,(R (R Z7242 u10 10) u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3764,Z7552,(R u12 Z150 12)⟩,⟨Z1448,Z5248,Z1448,Z1448⟩,⟨Z2276,Z5698,Z2276,Z2276⟩,⟨Z2987,(R Z6650 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),Z4220,Z7750,(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1582 93),Z5368,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z5811,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3095,(R (R Z6837 u28 28) u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u88 Z1022 88),Z4451,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1824,Z5478,Z1824,Z1824⟩,⟨Z2647,(R Z6082 u70 70),Z2647,Z2647⟩,⟨Z3303,(R (R Z7047 u10 10) u71 71),Z3303,Z3303⟩⟩,⟨⟨Z1254,Z4687,Z1254,Z1254⟩,⟨Z2041,Z5584,Z2041,Z2041⟩,⟨Z2794,(R Z6508 u28 28),Z2794,Z2794⟩,⟨Z3531,(R (R Z7268 u10 10) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z3826,Z7612,(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1476 29),Z5273,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),Z5716,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,Z6692,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4258,(R Z7799 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5403,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2522,Z5863,Z2522,Z2522⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6863 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1082 93),Z4531,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1840,Z5507,Z1840,Z1840⟩,⟨Z2677,(R Z6207 u10 10),Z2677,Z2677⟩,⟨Z3333,(R Z7154 u71 71),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1333 u10 10) u28 28),Z4723,(R (R Z1333 u10 10) u28 28),(R (R Z1333 u10 10) u28 28)⟩,⟨(R (R u42 (R Z2158 u10 10) 42) u46 46),Z5611,(R (R u42 (R Z2158 u10 10) 42) u46 46),(R (R u42 (R Z2158 u10 10) 42) u46 46)⟩,⟨(R u103 Z2830 103),Z6542,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3614,(R Z7321 u28 28),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7347 u28 28),(R u1 Z12 1)⟩,⟨Z1344,Z5194,Z1344,Z1344⟩,⟨Z2197,Z5620,Z2197,Z2197⟩,⟨Z2840,Z6550,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),Z3847,Z7625,(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),Z5280,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5723,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3028,(R (R (R Z6714 u10 10) u68 68) u70 70),Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4275,(R Z7810 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1650 88),Z5408,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2527 49),Z5868,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3180 u64 64),(R Z6870 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z1116 u24 24),Z4538,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1858,Z5515,Z1858,Z1858⟩,⟨Z2705,(R (R Z6232 u10 10) u64 64),Z2705,Z2705⟩,⟨Z3351,(R Z7174 u10 10),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R Z7391 u64 64),(R u65 Z34 65)⟩,⟨Z1378,Z5217,Z1378,Z1378⟩,⟨Z2235,Z5652,Z2235,Z2235⟩,⟨(R u88 Z2879 88),Z6582,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u12 Z520 12),Z3874,(R Z7713 u28 28),(R u12 Z520 12)⟩,⟨(R u29 Z1502 29),Z5309,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),Z5752,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3048,(R (R (R Z6756 u10 10) u68 68) u104 104),Z3048,Z3048⟩⟩,⟨⟨Z932,Z4350,(R Z7839 u64 64),Z932⟩,⟨Z1751,Z5432,Z1751,Z1751⟩,⟨Z2574,(R Z5990 u68 68),Z2574,Z2574⟩,⟨Z3229,(R Z6953 u70 70),Z3229,Z3229⟩⟩,⟨⟨(R Z1169 u24 24),Z4572,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1928,Z5536,Z1928,Z1928⟩,⟨Z2752,Z6382,Z2752,Z2752⟩,⟨Z3451,(R (R Z7216 u10 10) u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R Z7538 u64 64),(R u1 Z92 1)⟩,⟨Z1406,Z5235,Z1406,Z1406⟩,⟨(R u42 Z2253 42),Z5674,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z2959,(R (R Z6626 u64 64) u104 104),Z2959,Z2959⟩⟩,⟨⟨Z564,Z4202,(R Z7733 u104 104),Z564⟩,⟨(R u29 Z1554 29),Z5347,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2468 80),Z5787,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3083,(R (R Z6810 u68 68) u104 104),Z3083,Z3083⟩⟩,⟨⟨Z986,Z4404,Z986,Z986⟩,⟨Z1799,Z5461,Z1799,Z1799⟩,⟨(R u113 Z2612 113),(R Z6020 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3292,(R Z7016 u70 70),Z3292,Z3292⟩⟩,⟨⟨(R u88 Z1236 88),Z4604,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5573,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2778,Z6430,Z2778,Z2778⟩,⟨Z3495,(R (R (R Z7247 u10 10) u28 28) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3793,(R Z7578 u28 28),(R u1 Z195 1)⟩,⟨(R Z1460 u76 76),Z5258,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2293 u76 76),Z5703,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z2996 u106 106),Z6660,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4236,(R Z7769 u104 104),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5373,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z5816,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3100,(R Z6842 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u88 Z1033 88),Z4492,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1829,Z5496,Z1829,Z1829⟩,⟨Z2652,(R Z6148 u71 71),Z2652,Z2652⟩,⟨Z3309,(R (R Z7087 u71 71) u104 104),Z3309,Z3309⟩⟩,⟨⟨(R u93 Z1281 93),Z4696,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5592,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2813 u39 39),(R Z6518 u28 28),(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3555,(R (R Z7277 u10 10) u64 64),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7357,(R u65 Z21 65)⟩,⟨Z1349,Z5199,Z1349,Z1349⟩,⟨Z2210,Z5624,Z2210,Z2210⟩,⟨Z2852,Z6563,Z2852,Z2852⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3855,(R Z7632 u64 64),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1490 93),Z5284,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z5740,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3032,(R (R Z6724 u68 68) u70 70),Z3032,Z3032⟩⟩,⟨⟨Z901,Z4296,Z7819,Z901⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5413,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z5954 u68 68) u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3196,(R (R Z6880 u64 64) u68 68),Z3196,Z3196⟩⟩,⟨⟨(R Z1121 u24 24),Z4546,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1868 u68 68),Z5519,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2720 113),Z6276,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3359,(R Z7179 u10 10),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,Z7496,(R u1 Z39 1)⟩,⟨(R Z1383 u28 28),Z5221,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2239,Z5658,Z2239,Z2239⟩,⟨(R u49 Z2895 49),(R Z6598 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,Z3878,(R (R Z7717 u28 28) u64 64),Z550⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5313,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5759,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3052,(R (R Z6760 u10 10) u68 68),Z3052,Z3052⟩⟩,⟨⟨Z941,Z4358,(R Z7848 u64 64),Z941⟩,⟨Z1761,Z5442,Z1761,Z1761⟩,⟨(R u49 Z2578 49),(R Z5996 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3235 u64 64),(R (R Z6970 u64 64) u70 70),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u88 Z1178 88),Z4579,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1937,Z5540,Z1937,Z1937⟩,⟨Z2762,Z6392,Z2762,Z2762⟩,⟨Z3456,(R Z7222 u10 10),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R Z7542 u104 104),(R u1 Z102 1)⟩,⟨Z1410,Z5241,Z1410,Z1410⟩,⟨(R u42 (R u12 Z2257 12) 42),Z5678,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R u42 Z2965 42),Z6632,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),Z4210,(R Z7741 u104 104),(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28)⟩,⟨(R u29 Z1564 29),Z5357,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2480 80),Z5804,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3087,(R (R Z6817 u64 64) u68 68),Z3087,Z3087⟩⟩,⟨⟨Z993,Z4417,Z993,Z993⟩,⟨Z1815,Z5467,Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3296,(R (R Z7026 u64 64) u70 70),Z3296,Z3296⟩⟩,⟨⟨(R u88 Z1240 88),Z4614,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u103 Z2015 103),Z5577,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2782,Z6440,Z2782,Z2782⟩,⟨Z3503,(R Z7253 u10 10),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z3799,(R Z7585 u28 28),(R u14 Z265 14)⟩,⟨(R Z1465 u76 76),Z5264,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2304 45),Z5707,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3002,Z6674,Z3002,Z3002⟩⟩,⟨⟨(R Z776 u71 71),Z4246,Z7777,(R Z776 u71 71)⟩,⟨Z1606,Z5380,Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z5856,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3104,(R Z6850 u68 68),Z3104,Z3104⟩⟩,⟨⟨(R u29 Z1050 29),Z4514,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,Z5500,Z1833,Z1833⟩,⟨Z2668,(R Z6170 u10 10),Z2668,Z2668⟩,⟨Z3315,(R (R Z7106 u64 64) u71 71),Z3315,Z3315⟩⟩,⟨⟨(R u93 Z1293 93),Z4704,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5599,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u103 Z2819 103),(R (R Z6530 u28 28) u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3574,(R Z7283 u10 10),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R Z7372 u104 104),(R u65 Z25 65)⟩,⟨Z1356,Z5205,Z1356,Z1356⟩,⟨Z2214,Z5641,Z2214,Z2214⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6568 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3859,(R (R Z7696 u28 28) u64 64),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1494 93),Z5301,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),Z5744,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3037,(R (R Z6735 u68 68) u71 71),Z3037,Z3037⟩⟩,⟨⟨Z920,Z4313,(R Z7826 u64 64),Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5420,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z5962 u10 10) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3202,(R (R Z6904 u10 10) u70 70),Z3202,Z3202⟩⟩,⟨⟨(R u88 Z1132 88),Z4551,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u45 Z1879 45),Z5526,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2738,Z6352,Z2738,Z2738⟩,⟨Z3384,(R Z7183 u10 10),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R Z7515 u28 28),(R u65 Z69 65)⟩,⟨Z1389,Z5225,Z1389,Z1389⟩,⟨(R u42 Z2243 42),Z5662,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u113 Z2933 113),(R Z6603 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z556,Z3882,(R Z7721 u28 28),Z556⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5323,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5777,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3066,(R Z6774 u68 68),Z3066,Z3066⟩⟩,⟨⟨Z960,Z4370,Z960,Z960⟩,⟨Z1773,Z5450,Z1773,Z1773⟩,⟨(R u49 Z2588 49),(R Z6004 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3246,(R (R Z6986 u28 28) u70 70),Z3246,Z3246⟩⟩,⟨⟨(R Z1200 u71 71),Z4584,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R Z1946 u46 46),Z5547,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2769,(R Z6406 u28 28),Z2769,Z2769⟩,⟨Z3463,(R (R Z7239 u10 10) u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,Z7546,(R u65 Z129 65)⟩,⟨Z1441,Z5245,Z1441,Z1441⟩,⟨(R u12 Z2262 12),Z5695,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2979,Z6643,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4215,(R (R Z7747 u64 64) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),Z5363,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2493 49),Z5808,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3092,(R (R Z6833 u28 28) u68 68),Z3092,Z3092⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4427,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1821,Z5472,Z1821,Z1821⟩,⟨Z2639,(R Z6064 u70 70),Z2639,Z2639⟩,⟨Z3300,(R (R Z7039 u10 10) u71 71),Z3300,Z3300⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z4676,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),Z5581,(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,⟨Z2786,(R Z6496 u28 28),Z2786,Z2786⟩,⟨Z3512,(R (R Z7265 u10 10) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z317,Z3813,(R Z7606 u104 104),Z317⟩,⟨(R u29 Z1472 29),Z5268,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z5713,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3008,Z6684,Z3008,Z3008⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4251,Z7789,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5387,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z5860,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6857 u68 68) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u93 Z1070 93),Z4519,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z5504,Z1837,Z1837⟩,⟨Z2674,(R (R Z6202 u10 10) u104 104),Z2674,Z2674⟩,⟨Z3320,(R (R Z7145 u71 71) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z1316,Z4712,Z1316,Z1316⟩,⟨(R Z2133 u106 106),Z5605,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u103 Z2827 103),Z6536,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3594,(R Z7309 u28 28),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,(R Z7382 u64 64),(R u65 Z29 65)⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨Z2224,Z5645,Z2224,Z2224⟩,⟨Z2871,Z6574,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z515 12),Z3864,(R (R Z7707 u28 28) u104 104),(R u12 Z515 12)⟩,⟨(R u93 Z1498 93),Z5305,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),Z5748,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3044,(R (R Z6751 u10 10) u68 68),Z3044,Z3044⟩⟩,⟨⟨Z928,Z4326,(R Z7831 u64 64),Z928⟩,⟨(R u42 Z1723 42),Z5427,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2555 113),(R Z5978 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3208,(R (R Z6913 u10 10) u70 70),Z3208,Z3208⟩⟩,⟨⟨Z1148,Z4565,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5530,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2748,(R Z6370 u104 104),Z2748,Z2748⟩,⟨Z3433,(R (R Z7207 u10 10) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R (R Z7521 u28 28) u64 64),Z88⟩,⟨Z1396,Z5231,Z1396,Z1396⟩,⟨Z2248,Z5668,Z2248,Z2248⟩,⟨Z2946,(R Z6612 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z560 u76 76),Z3886,(R (R Z7726 u28 28) u64 64),(R Z560 u76 76)⟩,⟨(R u93 Z1533 93),Z5335,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5782,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3079,(R Z6799 u68 68),Z3079,Z3079⟩⟩,⟨⟨Z980,Z4386,Z980,Z980⟩,⟨Z1789,Z5455,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z6012 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3260,(R (R Z7000 u64 64) u70 70),Z3260,Z3260⟩⟩,⟨⟨(R u88 Z1231 88),Z4600,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1956,Z5555,Z1956,Z1956⟩,⟨Z2773,(R Z6420 u104 104),Z2773,Z2773⟩,⟨Z3488,(R (R Z7243 u10 10) u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3767,(R Z7556 u64 64),(R u12 Z155 12)⟩,⟨Z1450,Z5249,Z1450,Z1450⟩,⟨Z2285,Z5699,Z2285,Z2285⟩,⟨Z2990,(R Z6651 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4230,(R Z7753 u64 64),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1583 93),Z5369,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),Z5812,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3096,(R (R (R Z6838 u28 28) u64 64) u68 68),Z3096,Z3096⟩⟩,⟨⟨Z1024,Z4452,Z1024,Z1024⟩,⟨Z1825,Z5479,Z1825,Z1825⟩,⟨Z2648,(R Z6084 u70 70),Z2648,Z2648⟩,⟨Z3304,(R (R Z7048 u10 10) u71 71),Z3304,Z3304⟩⟩,⟨⟨(R u29 Z1255 29),Z4691,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,Z5585,Z2042,Z2042⟩,⟨Z2796,(R Z6510 u28 28),Z2796,Z2796⟩,⟨Z3533,(R (R (R Z7271 u10 10) u64 64) u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z3827,Z7614,(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1477 29),Z5274,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z5719,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3020,(R Z6700 u64 64),Z3020,Z3020⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4266,(R (R Z7802 u64 64) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1641 88),Z5404,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2523 49),Z5864,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6864 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1083 93),Z4533,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1844,Z5508,Z1844,Z1844⟩,⟨Z2678,(R Z6208 u10 10),Z2678,Z2678⟩,⟨Z3335,(R (R Z7157 u64 64) u71 71),Z3335,Z3335⟩⟩,⟨⟨Z1335,Z4727,Z1335,Z1335⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u46 46),Z5612,(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R u42 (R Z2159 u10 10) 42) u46 46)⟩,⟨Z2831,Z6543,Z2831,Z2831⟩,⟨Z3615,Z7325,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7348 u28 28),(R u1 Z18 1)⟩,⟨Z1345,Z5196,Z1345,Z1345⟩,⟨Z2198,Z5621,Z2198,Z2198⟩,⟨Z2841,Z6552,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),Z3850,(R Z7626 u64 64),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),Z5281,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z5724,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3029,(R (R Z6717 u68 68) u70 70),Z3029,Z3029⟩⟩,⟨⟨Z883,Z4278,(R (R Z7811 u64 64) u104 104),Z883⟩,⟨(R u80 Z1651 80),Z5409,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2528 49),Z5869,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6873 u64 64) u68 68),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z1117 u24 24),Z4539,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1865 u104 104),Z5516,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2708 113),(R Z6252 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3352,(R Z7175 u10 10),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3679,(R Z7490 u28 28),Z35⟩,⟨Z1380,Z5218,Z1380,Z1380⟩,⟨Z2236,Z5653,Z2236,Z2236⟩,⟨(R u88 Z2881 88),Z6587,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u12 Z522 12),Z3875,(R Z7714 u28 28),(R u12 Z522 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5310,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2409 109),Z5755,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3049,(R (R Z6757 u10 10) u68 68),Z3049,Z3049⟩⟩,⟨⟨Z933,Z4351,Z7844,Z933⟩,⟨Z1754,Z5437,Z1754,Z1754⟩,⟨Z2575,(R Z5992 u68 68),Z2575,Z2575⟩,⟨(R Z3232 u64 64),(R (R Z6958 u64 64) u70 70),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z1170 u24 24),Z4574,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1930,Z5537,Z1930,Z1930⟩,⟨Z2754,Z6384,Z2754,Z2754⟩,⟨Z3452,(R (R Z7219 u10 10) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R Z7539 u104 104),(R u1 Z99 1)⟩,⟨Z1407,Z5236,Z1407,Z1407⟩,⟨(R u42 Z2254 42),Z5675,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u42 Z2962 42),(R (R Z6628 u64 64) u104 104),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R u12 Z574 12),Z4203,Z7734,(R u12 Z574 12)⟩,⟨(R u29 Z1555 29),Z5352,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2471 80),Z5788,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3084,(R Z6811 u68 68),Z3084,Z3084⟩⟩,⟨⟨Z988,Z4410,Z988,Z988⟩,⟨(R u103 Z1808 103),Z5462,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),(R Z6022 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3293,(R Z7017 u70 70),Z3293,Z3293⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4606,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5574,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2779,Z6432,Z2779,Z2779⟩,⟨Z3498,(R Z7248 u10 10),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3794,(R Z7581 u28 28),(R (R Z244 u70 70) u71 71)⟩,⟨(R Z1462 u76 76),Z5259,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5704,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z2997 u106 106),Z6668,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4239,(R Z7770 u104 104),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),Z5376,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z5853,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3101,(R (R Z6847 u64 64) u68 68),Z3101,Z3101⟩⟩,⟨⟨(R Z1039 u68 68),Z4495,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1830,Z5497,Z1830,Z1830⟩,⟨Z2659,(R Z6150 u71 71),Z2659,Z2659⟩,⟨Z3312,(R Z7089 u71 71),Z3312,Z3312⟩⟩,⟨⟨(R u93 Z1286 93),Z4699,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5593,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2815,(R Z6520 u28 28),Z2815,Z2815⟩,⟨Z3566,(R Z7278 u10 10),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7363,(R u65 Z22 65)⟩,⟨Z1353,Z5202,Z1353,Z1353⟩,⟨Z2211,Z5638,Z2211,Z2211⟩,⟨(R (R Z2862 u24 24) u64 64),Z6564,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3856,(R (R Z7689 u28 28) u104 104),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1491 93),Z5298,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z5741,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3033,(R (R Z6725 u68 68) u70 70),Z3033,Z3033⟩⟩,⟨⟨Z906,Z4298,(R Z7822 u64 64),Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5415,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z5956 u68 68) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3198,(R (R (R Z6884 u10 10) u70 70) u71 71),Z3198,Z3198⟩⟩,⟨⟨(R u88 Z1122 88),Z4547,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5520,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2731,Z6278,Z2731,Z2731⟩,⟨Z3375,(R (R Z7180 u10 10) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R Z7500 u64 64),(R u1 Z41 1)⟩,⟨(R Z1384 u28 28),Z5222,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2240,Z5659,Z2240,Z2240⟩,⟨(R u49 Z2908 49),(R Z6599 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z551,Z3879,(R Z7718 u28 28),Z551⟩,⟨(R u29 Z1507 29),Z5316,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),Z5760,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3054,(R (R (R Z6763 u10 10) u64 64) u68 68),Z3054,Z3054⟩⟩,⟨⟨Z954,Z4360,Z954,Z954⟩,⟨(R Z1762 u106 106),Z5443,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2579 49),(R (R Z5998 u68 68) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3237,(R (R Z6982 u28 28) u70 70),Z3237,Z3237⟩⟩,⟨⟨(R u88 Z1179 88),Z4580,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1940,Z5541,Z1940,Z1940⟩,⟨Z2763,Z6396,Z2763,Z2763⟩,⟨Z3458,(R Z7223 u10 10),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R Z7543 u104 104),(R u1 Z103 1)⟩,⟨Z1411,Z5242,Z1411,Z1411⟩,⟨(R u42 (R u12 Z2258 12) 42),Z5679,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨Z2968,Z6634,Z2968,Z2968⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4211,(R Z7742 u104 104),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1565 29),Z5359,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2482 u104 104),Z5805,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3088,(R (R Z6829 u28 28) u68 68),Z3088,Z3088⟩⟩,⟨⟨Z999,Z4418,Z999,Z999⟩,⟨Z1818,Z5468,Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R Z6052 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3297,(R Z7027 u70 70),Z3297,Z3297⟩⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z4618,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5578,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2783,Z6444,Z2783,Z2783⟩,⟨Z3505,(R (R Z7256 u10 10) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3800,(R (R Z7587 u28 28) u64 64),(R u14 Z267 14)⟩,⟨(R u29 Z1468 29),Z5265,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z5708,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3003,Z6676,Z3003,Z3003⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4247,Z7778,(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5381,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2515 113),Z5857,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3105,(R Z6851 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u29 Z1051 29),Z4515,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,Z5501,Z1834,Z1834⟩,⟨Z2669,(R Z6182 u10 10),Z2669,Z2669⟩,⟨Z3316,(R (R (R Z7127 u28 28) u64 64) u71 71),Z3316,Z3316⟩⟩,⟨⟨(R u93 Z1299 93),Z4705,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z5602,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2821 103),(R (R Z6532 u28 28) u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3575,(R Z7285 u10 10),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R (R Z7376 u64 64) u104 104),(R u65 Z26 65)⟩,⟨Z1357,Z5206,Z1357,Z1357⟩,⟨Z2217,Z5642,Z2217,Z2217⟩,⟨Z2867,(R Z6570 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3860,(R (R Z7704 u28 28) u64 64),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1495 93),Z5302,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5745,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3038,(R (R Z6741 u68 68) u71 71),Z3038,Z3038⟩⟩,⟨⟨Z924,Z4314,Z7827,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5422,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R Z5966 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3205,(R (R (R Z6906 u10 10) u28 28) u70 70),Z3205,Z3205⟩⟩,⟨⟨(R u88 Z1134 88),Z4552,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5527,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2742,(R Z6358 u28 28),Z2742,Z2742⟩,⟨Z3385,(R (R Z7187 u10 10) u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R Z7516 u28 28),(R u65 Z70 65)⟩,⟨Z1391,Z5226,Z1391,Z1391⟩,⟨(R u42 Z2244 42),Z5663,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u113 Z2934 113),(R Z6604 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z557,Z3883,(R (R Z7722 u28 28) u64 64),Z557⟩,⟨(R u93 Z1527 93),Z5324,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),Z5779,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6778 u64 64) u68 68),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z962,Z4378,Z962,Z962⟩,⟨(R Z1786 u39 39),Z5452,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),(R Z6006 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3247,(R (R Z6987 u28 28) u70 70),Z3247,Z3247⟩⟩,⟨⟨(R u88 Z1228 88),Z4587,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1948 u46 46),Z5550,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2770,(R Z6408 u28 28),Z2770,Z2770⟩,⟨Z3464,(R (R (R Z7240 u10 10) u28 28) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,Z7548,(R u65 Z130 65)⟩,⟨Z1443,Z5246,Z1443,Z1443⟩,⟨Z2273,Z5696,Z2273,Z2273⟩,⟨Z2983,Z6647,Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4216,Z7748,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),Z5364,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2494 49),Z5809,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3093,(R (R Z6834 u28 28) u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u88 Z1016 88),Z4431,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1822,Z5475,Z1822,Z1822⟩,⟨Z2645,(R (R Z6070 u70 70) u104 104),Z2645,Z2645⟩,⟨Z3301,(R (R (R Z7045 u10 10) u71 71) u104 104),Z3301,Z3301⟩⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z4683,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),Z5582,(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,⟨Z2787,(R Z6500 u28 28),Z2787,Z2787⟩,⟨Z3527,(R (R Z7266 u10 10) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3823,(R Z7608 u104 104),(R Z321 u8 8)⟩,⟨(R u29 Z1473 29),Z5271,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z5714,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3009,(R Z6686 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4252,(R Z7797 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5388,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),Z5861,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6858 u68 68) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1076 93),Z4529,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z5505,Z1838,Z1838⟩,⟨Z2675,(R (R Z6204 u10 10) u104 104),Z2675,Z2675⟩,⟨Z3321,(R (R (R Z7151 u64 64) u71 71) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1328 u10 10) u28 28),Z4714,(R (R Z1328 u10 10) u28 28),(R (R Z1328 u10 10) u28 28)⟩,⟨(R u42 Z2150 42),Z5606,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2828,(R Z6538 u104 104),Z2828,Z2828⟩,⟨Z3595,(R Z7312 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3656,(R Z7387 u64 64),(R u65 Z30 65)⟩,⟨Z1374,Z5212,Z1374,Z1374⟩,⟨Z2225,Z5646,Z2225,Z2225⟩,⟨(R u88 Z2873 88),Z6575,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u12 Z517 12),Z3866,(R (R Z7708 u28 28) u104 104),(R u12 Z517 12)⟩,⟨(R u93 Z1499 93),Z5306,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),Z5749,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3045,(R (R (R Z6753 u10 10) u28 28) u68 68),Z3045,Z3045⟩⟩,⟨⟨Z929,Z4327,(R Z7832 u64 64),Z929⟩,⟨(R u42 Z1730 42),Z5428,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2556 113),(R Z5980 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3209,(R (R (R Z6916 u10 10) u64 64) u70 70),Z3209,Z3209⟩⟩,⟨⟨Z1160,Z4566,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5531,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2749,(R Z6372 u104 104),Z2749,Z2749⟩,⟨Z3434,(R Z7209 u10 10),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R Z7523 u104 104),(R u1 Z89 1)⟩,⟨Z1400,Z5232,Z1400,Z1400⟩,⟨(R u12 Z2249 12),Z5669,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u42 Z2952 42),(R Z6616 u104 104),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R Z561 u76 76),Z4190,(R Z7730 u28 28),(R Z561 u76 76)⟩,⟨(R u93 Z1535 93),Z5341,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5784,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3080,(R Z6801 u68 68),Z3080,Z3080⟩⟩,⟨⟨Z983,Z4399,Z983,Z983⟩,⟨(R u103 Z1796 103),Z5458,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2603 113),(R Z6014 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3261,(R (R Z7009 u70 70) u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u88 Z1232 88),Z4601,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1967,Z5556,Z1967,Z1967⟩,⟨Z2774,Z6424,Z2774,Z2774⟩,⟨Z3489,(R (R Z7244 u10 10) u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3769,Z7559,(R u12 Z156 12)⟩,⟨Z1452,Z5253,Z1452,Z1452⟩,⟨(R (R Z2290 u76 76) u106 106),Z5700,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z2993 u106 106),(R Z6652 u64 64),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),Z4232,(R Z7758 u64 64),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46)⟩,⟨(R u93 Z1590 93),Z5370,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z5813,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3097,(R Z6839 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R u88 Z1026 88),Z4466,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1826,Z5480,Z1826,Z1826⟩,⟨Z2649,(R (R Z6100 u64 64) u70 70),Z2649,Z2649⟩,⟨Z3305,(R (R (R Z7052 u10 10) u64 64) u71 71),Z3305,Z3305⟩⟩,⟨⟨(R u29 Z1266 29),Z4692,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2044,Z5586,Z2044,Z2044⟩,⟨Z2802,(R Z6512 u28 28),Z2802,Z2802⟩,⟨Z3534,(R Z7272 u10 10),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u39 39),Z3829,(R Z7617 u64 64),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5275,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2319 109),Z5720,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3021,(R Z6707 u64 64),Z3021,Z3021⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4270,(R Z7803 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5405,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2524 49),Z5865,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3158,(R Z6865 u68 68),Z3158,Z3158⟩⟩,⟨⟨Z1091,Z4534,Z1091,Z1091⟩,⟨Z1846,Z5509,Z1846,Z1846⟩,⟨Z2679,(R Z6210 u10 10),Z2679,Z2679⟩,⟨Z3337,(R (R Z7162 u64 64) u71 71),Z3337,Z3337⟩⟩,⟨⟨Z1336,Z4731,Z1336,Z1336⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u46 46),Z5613,(R (R u42 (R Z2161 u10 10) 42) u46 46),(R (R u42 (R Z2161 u10 10) 42) u46 46)⟩,⟨(R u103 Z2832 103),Z6544,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3616,Z7327,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35299 ok35299)
