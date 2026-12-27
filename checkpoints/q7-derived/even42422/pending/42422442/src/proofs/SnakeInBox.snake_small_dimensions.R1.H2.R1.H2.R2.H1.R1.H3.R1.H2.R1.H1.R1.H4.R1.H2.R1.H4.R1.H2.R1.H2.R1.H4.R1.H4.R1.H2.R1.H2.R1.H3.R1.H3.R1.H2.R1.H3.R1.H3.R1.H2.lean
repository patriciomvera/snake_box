import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s39792 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7584096321) (lf 6789077436038792790028) (lf 57349)) (node (lf 8412526040113556504708) (lf 918828892922937388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559197) (lf 9297942734051098345516) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 1071941932861472780) (lf 6376054815) (lf 6376054815))) (node (node (lf 7305658333200028598407) (lf 3260711) (lf 1062963871201722388) (lf 7305658333200028598407)) (node (lf 97318390292621) (lf 1080973874818842696) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575462789314) (lf 116559910174766) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 882790749182656534) (lf 7986798663) (lf 7986798663))) (node (node (lf 26939175837705) (lf 3539279) (lf 936857586492817464) (lf 26939175837705)) (node (lf 132503030849709) (lf 900815587817930768) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306960629957) (lf 7896107289032050409536) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 882806692436803640) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 153935386148872) (lf 3277185) (lf 153935386148872) (lf 153935386148872)) (node (lf 135801968418983) (lf 100066027552796) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248573974) (lf 137998641618964) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9224480056519836713138) (lf 1130534364192292972) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335435) (lf 3211529) (lf 936857583540027404) (lf 1335435)) (node (lf 8486322024707295297670) (lf 900815593925050414) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 7896071249239915102252) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 1130500273023090702) (lf 843843) (lf 843843))) (node (node (lf 7453250302387237781643) (lf 3309873) (lf 9002839852772854530070) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 1008922871206674499) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 7822284277342989189172) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040712) (lf 1130504672546062372) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 1044949476047650886) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 900825483422728208) (lf 12282388627) (lf 12282388627)) (node (lf 12322920480632667160590) (lf 9298122889031309770816) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 61030076637231) (lf 1107986673805738040) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10537312397) (lf 117653516083216) (lf 10537312397) (lf 10537312397)) (node (lf 106115288719541) (lf 8265096193911231774748) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159665344712) (lf 1130485978969063432) (lf 123159665344712) (lf 123159665344712)) (node (lf 16980549845) (lf 8559919828922833928200) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 936849887092736014) (lf 9463472261)) (node (lf 15637717129) (lf 900818892459933748) (lf 15637717129) (lf 15637717129)) (node (lf 12953526449) (lf 116559775957036) (lf 12953526449) (lf 12953526449)) (node (lf 1990851) (lf 1130538755930636302) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049477) (lf 3473723) (lf 936857585150640164) (lf 95118293049477)) (node (lf 131403519221927) (lf 16107462768) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638012041) (lf 116560312827956) (lf 15638012041) (lf 15638012041)) (node (lf 16175145161) (lf 882796796832153638) (lf 16175145161) (lf 16175145161))) (node (node (lf 7822230220957683957892) (lf 3506539) (lf 9076897092324469669996) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 14227767312) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 13690847308) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946225) (lf 114362497417243) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8191210140077751713934) (lf 864780749122306076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 417835) (lf 6715425577628246376478) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1062934733338279944) (lf 1728715) (lf 1728715)) (node (lf 16577781943) (lf 936831194992132104) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1543626759) (lf 3522845) (lf 936839991890591764) (lf 1543626759)) (node (lf 11745452171) (lf 1008906383028650038) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 7896026214343152943150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 138002669142036) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863536651) (lf 3342661) (lf 8707691961886615994416) (lf 43433863536651)) (node (lf 26941189365777) (lf 1134992876326060048) (lf 26941189365777) (lf 26941189365777)) (node (lf 12249124496039062568972) (lf 8265060179407863906358) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930637) (lf 1130504673351368752) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118208171532423) (lf 3277175) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772796967) (lf 9297942725255005323292) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726246480931749908) (lf 123159530176596) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057660081) (lf 138004548681836) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1466531) (lf 819744752982736926) (lf 1466531) (lf 1466531)) (node (lf 2056347) (lf 9298077834343338311710) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 1130494775330652172) (lf 8389369885) (lf 8389369885)) (node (lf 1007731) (lf 1098992667415445512) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 9002749775282748817420) (lf 548871)) (node (lf 10847144907794593103878) (lf 954857689941966892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16980091061) (lf 7379508371979579588652) (lf 16980091061) (lf 16980091061)) (node (lf 123160269340830) (lf 1107970729880502284) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 13490004103) (lf 3391789) (lf 9076861015148939018260) (lf 13490004103)) (node (lf 97318390243469) (lf 954875276826345539) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575395639430) (lf 123156980039726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 114359612391446) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225005488064806920) (lf 3490133) (lf 1098992670636671032) (lf 1225005488064806920)) (node (lf 12953460909) (lf 1135002771930857488) (lf 12953460909) (lf 12953460909)) (node (lf 8117504253868195217548) (lf 8265060184905422045248) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 114361558589496) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 221203) (lf 94568939094032) (lf 221203) (lf 221203)) (node (lf 7010591510958326464662) (lf 9298023790048298139676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650887) (lf 138000520839195) (lf 16577650887) (lf 16577650887)) (node (lf 64329148440629) (lf 1108015258960576620) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 7158066364012550996100) (lf 3358987) (lf 9076861010750892507148) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 107214061289518) (lf 15637733541) (lf 15637733541)) (node (lf 12819226783) (lf 105564659515436) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1130511268139532302) (lf 1892581) (lf 1892581))) (node (node (lf 42332338626571) (lf 3424565) (lf 936857584211116054) (lf 42332338626571)) (node (lf 26941189349391) (lf 14227767363) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455614601) (lf 7822320306140008218676) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145191) (lf 114360215437339) (lf 16175145191) (lf 16175145191))) (node (node (lf 3557007381) (lf 3490145) (lf 1107999870830952518) (lf 3557007381)) (node (lf 1482805) (lf 12885426192) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 9298239982621621616704) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503521126143398363182) (lf 114362363895876) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14832345229) (lf 138549404860432) (lf 14832345229) (lf 14832345229)) (node (lf 12953526455) (lf 117658213859356) (lf 12953526455) (lf 12953526455)) (node (lf 778323) (lf 792718755695558664) (lf 778323) (lf 778323)) (node (lf 16443416757) (lf 936826796945555464) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 10000375941) (lf 3391763) (lf 9002839848374808018958) (lf 10000375941)) (node (lf 15637880969) (lf 1008905283517022260) (lf 15637880969) (lf 15637880969)) (node (lf 614467) (lf 123156845821996) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1130493676355878932) (lf 7315726437) (lf 7315726437))) (node (node (lf 774704907278172292) (lf 3375425) (lf 1098992669294493732) (lf 774704907278172292)) (node (lf 131403384971407) (lf 16912449603) (lf 131403384971407) (lf 131403384971407)) (node (lf 7181279307) (lf 9298239976024551850036) (lf 7181279307) (lf 7181279307)) (node (lf 7315742795) (lf 114360350629926) (lf 7315742795) (lf 7315742795))) (node (node (lf 3691175955) (lf 3162479) (lf 3691175955) (lf 3691175955)) (node (lf 134702591025317) (lf 16912449552) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 117661435084876) (lf 16309182611) (lf 16309182611)) (node (lf 7584194665) (lf 1130531063107223622) (lf 7584194665) (lf 7584194665))) (node (node (lf 15101075613) (lf 954852741669879836) (lf 15101075613) (lf 15101075613)) (node (lf 1548459) (lf 7527091324072197799966) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1130537656016338952) (lf 1663131) (lf 1663131)) (node (lf 2023669) (lf 6789194527430081380360) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4764917767) (lf 3473695) (lf 7231952420594004721684) (lf 4764917767)) (node (lf 24741897609229) (lf 13087719478) (lf 24741897609229) (lf 24741897609229)) (node (lf 7822338331541218279556) (lf 8265006131814288850990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 1071941933398343700) (lf 15906676901) (lf 15906676901))) (node (node (lf 81605370723245044522893318) (lf 3293511) (lf 936856486444302384) (lf 81605370723245044522893318)) (node (lf 62125695688721) (lf 900806791724777488) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912724082885) (lf 8265096208204882935862) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 1130512369932877872) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851410) (lf 3187075) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 65424767508503) (lf 7379508363183486566428) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416773) (lf 123159664394326) (lf 16443416773) (lf 16443416773)) (node (lf 1085498367919390896) (lf 138005085552756) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10773348923200854310916) (lf 1080953531370700830) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575917) (lf 1080950779504345118) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 828747552983023628) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 6493893502061884063756) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 7305703363693911605260) (lf 1204357)) (node (lf 11745419399) (lf 1080971124496269356) (lf 11745419399) (lf 11745419399)) (node (lf 1564735) (lf 8855247897879028072492) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 1130484879860072462) (lf 1843421) (lf 1843421))) (node (node (lf 1006739467) (lf 3359023) (lf 936839992024809494) (lf 1006739467)) (node (lf 103915460010125) (lf 1135019269370642508) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259986953) (lf 7527091336166825705524) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1130533258909286422) (lf 16040911047) (lf 16040911047))) (node (node (lf 3422724115) (lf 3473751) (lf 8560181070686570725444) (lf 3422724115)) (node (lf 1080969475564880044) (lf 98961281417232) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854109071898083468) (lf 963875879145553984) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167116) (lf 1130531062167699512) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269907) (lf 107214061027344) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651826838) (lf 109961632350236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 138005084799003) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798452) (lf 1108016360619688046) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 6789077437138304417806) (lf 2483101701)) (node (lf 12416508041) (lf 1080959579020197934) (lf 12416508041) (lf 12416508041)) (node (lf 4362592305) (lf 7896125292435443646508) (lf 4362592305) (lf 4362592305)) (node (lf 1876131) (lf 138002669092878) (lf 1876131) (lf 1876131))) (node (node (lf 42333143965709) (lf 3408183) (lf 1107999867609726998) (lf 42333143965709)) (node (lf 25841409253391) (lf 14362894422) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399365) (lf 9298077846437966217268) (lf 14027399365) (lf 14027399365)) (node (lf 1908967) (lf 1044925283906158628) (lf 1908967) (lf 1908967))) (node (node (lf 99516339626131) (lf 3195235) (lf 1099005866386817128) (lf 99516339626131)) (node (lf 64325255864357) (lf 13422362640) (lf 64325255864357) (lf 64325255864357)) (node (lf 131955422757064) (lf 13422411848) (lf 131955422757064) (lf 131955422757064)) (node (lf 1080995317913796782) (lf 1062957274601717828) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960965571011592206) (lf 734173611149213724) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1515701) (lf 138548935098396) (lf 1515701) (lf 1515701)) (node (lf 679963) (lf 882790748243132424) (lf 679963) (lf 679963)) (node (lf 9298262528114529304756) (lf 6789068426640514777096) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 1071971070053826574) (lf 13221666949)) (node (lf 1044936279761125512) (lf 1135014320561684532) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663171) (lf 6715425586424339398702) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1130500273425743892) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046286980775231620) (lf 3506497) (lf 9076590809066900946982) (lf 7527046286980775231620)) (node (lf 7010555477762724118670) (lf 819740897712504848) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 7527136373262611120182) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1062940781927301158) (lf 15906726059) (lf 15906726059))) (node (node (lf 5838725143) (lf 3424627) (lf 5838725143) (lf 5838725143)) (node (lf 134702322458773) (lf 6715389547731715719196) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 138552156323916) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107241) (lf 1130534361642156102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15033958558) (lf 1135014318951071772) (lf 15033958558) (lf 15033958558)) (node (lf 1564843) (lf 9297978755151535980574) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1130481581190922252) (lf 6510321741) (lf 6510321741)) (node (lf 2023609) (lf 8560081958509419560968) (lf 2023609) (lf 2023609)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 9002839851673342902292) (lf 11208302727)) (node (lf 33538124849165) (lf 1135012670153392192) (lf 33538124849165) (lf 33538124849165)) (node (lf 1630279) (lf 8265060175009817395246) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1130538756333289492) (lf 1892455) (lf 1892455))) (node (node (lf 86871016292486) (lf 3391821) (lf 1044949474571255856) (lf 86871016292486)) (node (lf 62126769446929) (lf 864785690750451728) (lf 62126769446929) (lf 62126769446929)) (node (lf 112713566560397) (lf 117659958689846) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091627) (lf 1130531061630828592) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1543675913) (lf 3416479) (lf 1543675913) (lf 1543675913)) (node (lf 93694038668630720082395158) (lf 8264952078723155656732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 131956428636256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 1130533264412213352) (lf 7986913395) (lf 7986913395))) (node (node (lf 11611185285) (lf 13087522846) (lf 11611185285) (lf 11611185285)) (node (lf 4094074909) (lf 117658348077086) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 1130511268005314572) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054703836) (lf 6493920523659648335884) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 936849886958518284) (lf 1204359)) (node (lf 15503515783) (lf 11543273516) (lf 15503515783) (lf 15503515783)) (node (lf 4228309039) (lf 8264961094718503436332) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 738675560569667598) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3522863) (lf 9076590800270807924758) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 138551552344142) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1477237857281687560) (lf 100067638165556) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15503777959) (lf 1130538756467507222) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 3440987) (lf 1098992671441977412) (lf 12013707411)) (node (lf 92487031301390908245950482) (lf 864791188308672528) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 52232104501263) (lf 12885540928) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298226494919463764140) (lf 1130534360702631992) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10478164980977407000588) (lf 109964249595920) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 3825655861) (lf 112160655638556) (lf 3825655861) (lf 3825655861)) (node (lf 15101239497) (lf 1130481580922486792) (lf 15101239497) (lf 15101239497)) (node (lf 16443662549) (lf 6493884492663606050824) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 936839991487938574) (lf 4630618117)) (node (lf 11879620745) (lf 11677491246) (lf 11879620745) (lf 11879620745)) (node (lf 12953575609) (lf 1008900880974069804) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 1071941932995690510) (lf 1892515) (lf 1892515))) (node (node (lf 81000833945388945089052676) (lf 3211577) (lf 936845490522554404) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169870) (lf 15033172035) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13490495625) (lf 12080234548) (lf 13490495625) (lf 13490495625)) (node (lf 16175145189) (lf 792724804284579878) (lf 16175145189) (lf 16175145189))) (node (node (lf 810733704834072708) (lf 3228009) (lf 1108015264664830060) (lf 810733704834072708)) (node (lf 93091568025198314593337380) (lf 116553870327824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 123158724870216) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 1098986071620747332) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12819095703) (lf 878297595318222876) (lf 12819095703) (lf 12819095703)) (node (lf 499739) (lf 7895990176750040891422) (lf 499739) (lf 499739)) (node (lf 2056413) (lf 114359612276744) (lf 2056413) (lf 2056413)) (node (lf 13798700558169410289718) (lf 8559955857719852957704) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 9002686729286012026900) (lf 1006706695)) (node (lf 3154485291) (lf 864791194952532022) (lf 3154485291) (lf 3154485291)) (node (lf 55531042086981) (lf 9297969756748374245422) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 1130511268542185492) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603766799) (lf 3195205) (lf 1062963872409681958) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 85767141687312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 42336231399437) (lf 9298023804341949300790) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1130537658029604902) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 3309941) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 8855211860285916020764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509879364) (lf 1135039055815114830) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192074417) (lf 1130538759688732742) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 417827) (lf 774708756708950046) (lf 417827) (lf 417827)) (node (lf 1466523) (lf 105563719991326) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 698140415009931276) (lf 8389369941) (lf 8389369941)) (node (lf 1908921) (lf 936857583271591944) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 936857584076898324) (lf 13355835527)) (node (lf 90673421184014633310388236) (lf 918844288233209928) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98531217821732469624815622) (lf 1080959575597367342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 792718756635082774) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 3539277) (lf 9076861030542101807152) (lf 783713206178758790)) (node (lf 11216124835161333678096) (lf 1080958476085461008) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 114912724033677) (lf 9298239977124063477814) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 1130534360165761072) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1261038683465875464) (lf 3539325) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 101717107957927) (lf 7527091322972686172188) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672326) (lf 85221278965768) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662515) (lf 1130537662458789992) (lf 16443662515) (lf 16443662515))) (node (node (lf 15369281669) (lf 878300894926897196) (lf 15369281669) (lf 15369281669)) (node (lf 8389107741) (lf 6715398563727063498796) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 138002669076492) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 8559955859918876213260) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 90117) (lf 211113749512256) (lf 936831195260567564) (lf 90117)) (node (lf 1368103) (lf 918841537910636588) (lf 1368103) (lf 1368103)) (node (lf 16980123837) (lf 95669054717996) (lf 16980123837) (lf 16980123837)) (node (lf 6375989279) (lf 1130534357749841932) (lf 6375989279) (lf 6375989279))) (node (node (lf 1122313) (lf 3309863) (lf 1071971070456479764) (lf 1122313)) (node (lf 130304007577771) (lf 13422362691) (lf 130304007577771) (lf 130304007577771)) (node (lf 963880284776317062) (lf 117659421818926) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 1130511268676403222) (lf 7986798631) (lf 7986798631))) (node (node (lf 10035244958226898321416) (lf 3391829) (lf 1044949475108126776) (lf 10035244958226898321416)) (node (lf 12953460911) (lf 95662746484752) (lf 12953460911) (lf 12953460911)) (node (lf 121509793800333) (lf 109964048269376) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 1130511270958104632) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1269787) (lf 89620801110032) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 7527136358968959959068) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134471) (lf 137998775836694) (lf 14430134471) (lf 14430134471)) (node (lf 2007157) (lf 1130537662727225452) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597579) (lf 3227913) (lf 1044949472155336716) (lf 1597579)) (node (lf 11879637157) (lf 900815587818102830) (lf 11879637157) (lf 11879637157)) (node (lf 12953575583) (lf 8265006130714777223212) (lf 12953575583) (lf 12953575583)) (node (lf 942187) (lf 828747553117241358) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 3326259) (lf 9076626829067826954262) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1080980471888609364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514274869385) (lf 7896071253637961613364) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621353597059760200) (lf 882795697320525860) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1220629) (lf 3408225) (lf 1062963874557165638) (lf 1220629)) (node (lf 16308953267) (lf 954868679756480528) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879339945998) (lf 117660629778496) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 61029808201775) (lf 1130538758749208632) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 12684861589) (lf 123156241842192) (lf 12684861589) (lf 12684861589)) (node (lf 12416639157) (lf 8855392004271011168284) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 738675560167014408) (lf 778333) (lf 778333)) (node (lf 16980549813) (lf 6493893499862860808200) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 8560117990604973473806) (lf 10000343173)) (node (lf 12416589961) (lf 918841538447507508) (lf 12416589961) (lf 12416589961)) (node (lf 869299194305118384) (lf 117659287601196) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 698140415546802196) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093893) (lf 3506491) (lf 1044949473765949476) (lf 112710479093893)) (node (lf 131403519221903) (lf 16107044931) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560226109437932765320) (lf 117659824472116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908937) (lf 1130511269750145062) (lf 1908937) (lf 1908937))) (node (node (lf 954862087519248516) (lf 3195245) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134702322573477) (lf 14362001424) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 7584211049) (lf 114362498113606) (lf 7584211049) (lf 7584211049))) (node (node (lf 12953313437) (lf 900809546141335580) (lf 12953313437) (lf 12953313437)) (node (lf 94905178124558540946620442) (lf 7084360459103108497438) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 1130533257969762312) (lf 2056403) (lf 2056403)) (node (lf 16577650871) (lf 936838891573641224) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 6789194534027151147028) (lf 2617368583)) (node (lf 15772016811) (lf 1135007172595253302) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943859833552900) (lf 8264961095818015064110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 1044920335634071572) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3162439) (lf 9002839867066505691184) (lf 43433863667727)) (node (lf 62125695688749) (lf 10469212176) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249124504285601153036) (lf 112162400469046) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930605) (lf 882802294390292528) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782210711) (lf 3309943) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508531) (lf 95667980976156) (lf 65424767508531) (lf 65424767508531)) (node (lf 12544308438262509764628) (lf 9298239993616737894484) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132506789224625) (lf 130855843618926) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1351717) (lf 864780749256523806) (lf 1351717) (lf 1351717)) (node (lf 9224227824150015983770) (lf 112160789856286) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 792718755963994124) (lf 15101305037) (lf 15101305037)) (node (lf 1007723) (lf 1107999866670202888) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 6789149493632830849036) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 954870334929666092) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12684992669) (lf 7527082324569524437036) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 1130538755796418572) (lf 1843297) (lf 1843297))) (node (node (lf 13490004101) (lf 3457325) (lf 936838892513165334) (lf 13490004101)) (node (lf 130304007577765) (lf 1008918477656555596) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 131953073193006) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 138002669158422) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225005488064790536) (lf 3539285) (lf 1107999869891428408) (lf 1225005488064790536)) (node (lf 16174686381) (lf 11677319184) (lf 16174686381) (lf 16174686381)) (node (lf 8707800064226900869260) (lf 9298077853035035983936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 138002669436984) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 221195) (lf 94562496643088) (lf 221195) (lf 221195)) (node (lf 9076653869361651925158) (lf 105563585773596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430036119) (lf 96767426125872) (lf 14430036119) (lf 14430036119)) (node (lf 68727329300565) (lf 1130538762238869612) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1089541) (lf 3391755) (lf 6493920524759159963662) (lf 1089541)) (node (lf 12416589991) (lf 1008901980485435427) (lf 12416589991) (lf 12416589991)) (node (lf 864796144030826654) (lf 7527172396562072010796) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 891797947900542990) (lf 1925349) (lf 1925349))) (node (node (lf 42333143932939) (lf 3506485) (lf 1044949472826425366) (lf 42333143932939)) (node (lf 26941189316623) (lf 14228676692) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012103) (lf 109963242962996) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 114360216412196) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5704491029) (lf 3514795) (lf 9076861042636729712710) (lf 5704491029)) (node (lf 31339638579237) (lf 918844280247222288) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353741) (lf 131954281152576) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090799) (lf 138002669535300) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8117414155484147122316) (lf 1335312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1515703) (lf 9298167905236374257692) (lf 1515703) (lf 1515703)) (node (lf 778315) (lf 1130500272620437512) (lf 778315) (lf 778315)) (node (lf 139104664461525) (lf 8559928836122088685576) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11074117765) (lf 3522835) (lf 936856484162600974) (lf 11074117765)) (node (lf 828759099600830600) (lf 1080962877555081268) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 680003) (lf 9298239971626505338924) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 747682760227078164) (lf 7852597349) (lf 7852597349))) (node (node (lf 918820095354028164) (lf 3408193) (lf 1107999868549251108) (lf 918820095354028164)) (node (lf 105015105872015) (lf 16913031292) (lf 105015105872015) (lf 105015105872015)) (node (lf 5167996939) (lf 131953475846196) (lf 5167996939) (lf 5167996939)) (node (lf 109412288176133265261412394) (lf 138002669289510) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5838659603) (lf 3244399) (lf 5838659603) (lf 5838659603)) (node (lf 134702591025301) (lf 7084261378811794538524) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 9298167931624653324364) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695729) (lf 1062958374113345606) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12886196380) (lf 963859940924637212) (lf 12886196380) (lf 12886196380)) (node (lf 1548443) (lf 819741998834958366) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1107970729612066824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577896633) (lf 7231916385199915925512) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 7305739396888977145876) (lf 4765048839)) (node (lf 26941055082509) (lf 954868685058244672) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 105564793733166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1130534358286712852) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911371) (lf 3342663) (lf 8560172052492199690288) (lf 96217938911371)) (node (lf 35737416605713) (lf 10603446288) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323595) (lf 9298113876334496874550) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016824881924623630630988) (lf 114361021718576) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 963870385950048390) (lf 3219847) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 30239992635415) (lf 7527082315773431414812) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295802005) (lf 131955757547606) (lf 14295802005) (lf 14295802005)) (node (lf 1085498367650955440) (lf 135253890130038) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10773348927598900822020) (lf 1080971123556745246) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362575901) (lf 10603839518) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 828739305504964620) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 936826797213990924) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 936845488911941644) (lf 1335429)) (node (lf 15503581351) (lf 1135001675037114412) (lf 15503581351) (lf 15503581351)) (node (lf 4362592311) (lf 9297969755648862617644) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 675618011243266062) (lf 15101305041) (lf 15101305041))) (node (node (lf 5033287691) (lf 3408175) (lf 6789194535126662774806) (lf 5033287691)) (node (lf 130304812884133) (lf 13691543628) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 819754093462863924) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1071941933532561430) (lf 16040911015) (lf 16040911015))) (node (node (lf 5570207763) (lf 3490135) (lf 1044949475913433156) (lf 5570207763)) (node (lf 1466419) (lf 954862082686615568) (lf 1466419) (lf 1466419)) (node (lf 61028197556295) (lf 1008911876090347584) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 1062950674377408539) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1269899) (lf 105564055535632) (lf 1269899) (lf 1269899)) (node (lf 9076653868811560468630) (lf 7822338307344378200092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761493) (lf 698134917183275016) (lf 1761493) (lf 1761493)) (node (lf 13724904574675183108148) (lf 1130538762373087342) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 936831195394785294) (lf 4630585349)) (node (lf 15637880999) (lf 1080971124630487086) (lf 15637880999) (lf 15637880999)) (node (lf 4362575929) (lf 8265060173910305767468) (lf 4362575929) (lf 4362575929)) (node (lf 1925351) (lf 1044920335231418382) (lf 1925351) (lf 1925351))) (node (node (lf 42334217707533) (lf 3424567) (lf 9076861016248450646038) (lf 42334217707533)) (node (lf 34637770711055) (lf 1080987063388209219) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035269) (lf 112162266251316) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 1062939682415673380) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283283) (lf 3342691) (lf 1108013065641574504) (lf 117110136283283)) (node (lf 64325255864341) (lf 1008918473160097808) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429430988) (lf 116561655005256) (lf 131956429430988) (lf 131956429430988)) (node (lf 1080995317913796782) (lf 1130533261996294212) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960982613777399830) (lf 774708756574732316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581241) (lf 7527046288075924013086) (lf 1581241) (lf 1581241)) (node (lf 104576584825608356753915930) (lf 1130511267736879112) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023543) (lf 7231790284410349322248) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221798021) (lf 3473689) (lf 1107999867072856078) (lf 13221798021)) (node (lf 1044936280432230536) (lf 12080930868) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1728707) (lf 7379508373079091216430) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 828747553519894548) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828892453707908) (lf 3522881) (lf 936856485773213734) (lf 918828892453707908)) (node (lf 8781505959783715651750) (lf 864776894657298448) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1053954476615417994) (lf 7822284278442500816950) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 1130533259983028262) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 3178869) (lf 5838921751) (lf 5838921751)) (node (lf 6936804533563976614036) (lf 7379472334386467536924) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327672045637) (lf 14227767374) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107217) (lf 1098987171132375110) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15033958556) (lf 10940022812) (lf 15033958556) (lf 15033958556)) (node (lf 1564827) (lf 100066161770526) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 698139315498287116) (lf 8389402717) (lf 8389402717)) (node (lf 2007273) (lf 936849886690082824) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 7305793440084505690132) (lf 13355786375)) (node (lf 59926403915789) (lf 12886237248) (lf 59926403915789) (lf 59926403915789)) (node (lf 47834058006599) (lf 112161863598126) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 738675561106538518) (lf 7449944167) (lf 7449944167))) (node (node (lf 95667109314694) (lf 3440973) (lf 1062963873080770608) (lf 95667109314694)) (node (lf 11215908654132681342992) (lf 900814488306286608) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886871693) (lf 8855446061760190873654) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 1062946279485440048) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3825393685) (lf 3441021) (lf 3825393685) (lf 3825393685)) (node (lf 93696104730989123407855638) (lf 9297969746852769595420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 138553498501216) (lf 1761367) (lf 1761367)) (node (lf 111830139851395719213236274) (lf 1071984265065775208) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 15369347237) (lf 783720904101576748) (lf 15369347237) (lf 15369347237)) (node (lf 8389107765) (lf 123155906297886) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 891797947766325260) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703804) (lf 6789068428839538032652) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 8707691942095406694412) (lf 1335431)) (node (lf 100617059360903) (lf 13087637548) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309023) (lf 100067101294636) (lf 4228309023) (lf 4228309023)) (node (lf 827427) (lf 747682759824424974) (lf 827427) (lf 827427))) (node (node (lf 11476787339) (lf 3178801) (lf 936849887629606934) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 639043) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1477237857281671176) (lf 7379562419573154644020) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 9076870068535266164902) (lf 747687708499165220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 3473755) (lf 1107999870696734788) (lf 14161191059)) (node (lf 12282405043) (lf 918834384642424848) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 8265096213702441074752) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007367613317292) (lf 1098979471933243419) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10478164998020038606868) (lf 112163272884240) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362543159) (lf 963856087936253980) (lf 4362543159) (lf 4362543159)) (node (lf 1843413) (lf 698139315229851656) (lf 1843413) (lf 1843413)) (node (lf 16443662517) (lf 7231754255613330292744) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 6789194530728616263694) (lf 2483200005)) (node (lf 15637815461) (lf 13087653934) (lf 15637815461) (lf 15637815461)) (node (lf 12953575601) (lf 11543363628) (lf 12953575601) (lf 12953575601)) (node (lf 1990891) (lf 1130534357884059662) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017446539126980612) (lf 3277113) (lf 9002803831672416895012) (lf 81000834017446539126980612)) (node (lf 97318524510375) (lf 15033983072) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595131529) (lf 7896161325630509187124) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908965) (lf 1130500274633703462) (lf 1908965) (lf 1908965))) (node (node (lf 954848892909928580) (lf 3260777) (lf 1108019662711341172) (lf 954848892909928580)) (node (lf 93091568025198314593337364) (lf 138546787237904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7718215763) (lf 131954818023496) (lf 7718215763) (lf 7718215763)) (node (lf 1974385) (lf 1130537660042870852) (lf 1974385) (lf 1974385))) (node (node (lf 14966579351) (lf 810737553593761820) (lf 14966579351) (lf 14966579351)) (node (lf 1007677) (lf 8264925058224903012382) (lf 1007677) (lf 1007677)) (node (lf 1810587) (lf 138002669043720) (lf 1810587) (lf 1810587)) (node (lf 16577880279) (lf 9076464691784659927048) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 9076473705580984451092) (lf 1543577607)) (node (lf 11745468587) (lf 878307492667850806) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943860034904130) (lf 98967723868206) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 891797948303196180) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789811215) (lf 3227973) (lf 1107999868683468838) (lf 43432789811215)) (node (lf 8781505959233624260750) (lf 954848888546885648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 105565330604086) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 1107976778201088038) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615985488019) (lf 3342709) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 94568469331996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544200348022960848916) (lf 16107044942) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507191877809) (lf 127557308735592) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1351843) (lf 878296495940796446) (lf 1351843) (lf 1351843)) (node (lf 2056371) (lf 109961766567966) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 1130485979237498892) (lf 6241820701) (lf 6241820701)) (node (lf 135256306679992) (lf 1044949471886901256) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 8707754996888236507156) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 109964249645128) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 1135002771931119662) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 1130500273559961622) (lf 7986864231) (lf 7986864231))) (node (node (lf 9346855575561) (lf 3359055) (lf 7305793459875714990136) (lf 9346855575561)) (node (lf 11216124835161333661712) (lf 11543085072) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 130306960662733) (lf 131953610063926) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 1098975076504469552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 153933104447496) (lf 3383707) (lf 153933104447496) (lf 153933104447496)) (node (lf 101717107859607) (lf 7822239228152575868956) (lf 101717107859607) (lf 101717107859607)) (node (lf 12617996332616565440534) (lf 137998104748044) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880275) (lf 1108013062084804712) (lf 16577880275) (lf 16577880275))) (node (node (lf 99517413499013) (lf 900814494413422636) (lf 99517413499013) (lf 99517413499013)) (node (lf 95509714830349899516968988) (lf 7527055302971760164908) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510338127) (lf 1044920335097200652) (lf 6510338127) (lf 6510338127)) (node (lf 8389533793) (lf 8707529812508821061644) (lf 8389533793) (lf 8389533793)))))) (node (node (node (node (node (lf 286725) (lf 1729450434148171840) (lf 6493992581253686394892) (lf 286725)) (node (lf 10846928735012479320070) (lf 94568939372588) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12685058221) (lf 6715425585324827770924) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 1098963530625744908) (lf 15101321375) (lf 15101321375))) (node (node (lf 4899086345) (lf 3326247) (lf 1098992668220751892) (lf 4899086345)) (node (lf 130303739125925) (lf 13423370312) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035937878814244998) (lf 8855446057362144362542) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 891797948437413910) (lf 6912794663) (lf 6912794663))) (node (node (lf 1224988445433233416) (lf 3424597) (lf 1062963873617641528) (lf 1224988445433233416)) (node (lf 16174686383) (lf 1008901980485435408) (lf 16174686383) (lf 16174686383)) (node (lf 130305886822541) (lf 7822338327135587500096) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 891813891691561016) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 237595) (lf 86865915133968) (lf 237595) (lf 237595)) (node (lf 135802505322663) (lf 7822284264148849655836) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134423) (lf 90170356359204) (lf 14430134423) (lf 14430134423)) (node (lf 68727329415253) (lf 1108015258624950299) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1335443) (lf 3293449) (lf 1062963870664851468) (lf 1335443)) (node (lf 12416508069) (lf 900827139535339566) (lf 12416508069) (lf 12416508069)) (node (lf 12819292335) (lf 8855301941074556616748) (lf 12819292335) (lf 12819292335)) (node (lf 942115) (lf 1130504671069667342) (lf 942115) (lf 942115))) (node (node (lf 15944059559947) (lf 3375413) (lf 936856484699471894) (lf 15944059559947)) (node (lf 1433647) (lf 1135023667417153620) (lf 1433647) (lf 1433647)) (node (lf 14027399367) (lf 8265006135112823734324) (lf 14027399367) (lf 14027399367)) (node (lf 1621357445551800392) (lf 891802896575283236) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1946329107) (lf 3440993) (lf 1071971073811923014) (lf 1946329107)) (node (lf 16308920467) (lf 1008911876090232848) (lf 16308920467) (lf 16308920467)) (node (lf 12322920488879339913230) (lf 9298167925027583557696) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110620845065368920025317422) (lf 891820488761327684) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14832345237) (lf 131952334995472) (lf 14832345237) (lf 14832345237)) (node (lf 12416639157) (lf 9298113862040845713436) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 747682759421771784) (lf 761939) (lf 761939)) (node (lf 16443547861) (lf 7231763262812585050120) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 8707691943194918322190) (lf 11074084997)) (node (lf 15637881009) (lf 954862087988478004) (lf 15637881009) (lf 15637881009)) (node (lf 565315) (lf 8855446056262632734764) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1130485979774369812) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835717) (lf 3277117) (lf 1062963872275464228) (lf 112711552835717)) (node (lf 96218744414351) (lf 16107724912) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 9298167918430513791028) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 891803996086911014) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3244397) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 15033171984) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 9298113888429124780108) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913457) (lf 138002669551686) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15100797085) (lf 918823944650850332) (lf 15100797085) (lf 15100797085)) (node (lf 1564861) (lf 98966650126366) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1071941932593037320) (lf 1728667) (lf 1728667)) (node (lf 1112522164304265398) (lf 7305658325498614562824) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 7305703368091958116372) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 12215148598) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111747322053) (lf 100067235512366) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1130531059751780372) (lf 16443613413) (lf 16443613413))) (node (node (lf 81604190059559036492267526) (lf 3211591) (lf 9076626843361478115376) (lf 81604190059559036492267526)) (node (lf 35737416622097) (lf 774706000279355408) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827939107644646129676) (lf 1008906378532208694) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 1130511270421233712) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 819742003734659206) (lf 3342711) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772698647) (lf 6715425576528734748700) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916693) (lf 131955623329876) (lf 14295916693) (lf 14295916693)) (node (lf 1085498367919587536) (lf 138004682899566) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10773132750418740527108) (lf 900827138461597726) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1548349) (lf 963857187447881758) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 1130500272888872972) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 9003056017858387312648) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 6789194529629104635916) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1008900885470511148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091053) (lf 7822230229749414133804) (lf 16980091053) (lf 16980091053)) (node (lf 193520556818524) (lf 698139315632504846) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 109960357789828) (lf 3506477) (lf 6494001593950499291158) (lf 109960357789828)) (node (lf 103915728511117) (lf 1008918473160097859) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259987013) (lf 138550143057966) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1044920335768289302) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 3359063) (lf 9076861034940148318264) (lf 1204243)) (node (lf 132504104607917) (lf 864790088797028368) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132620) (lf 112163071557696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 1044936279022436408) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1286299) (lf 107213926793232) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651925142) (lf 7527172387765978988572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577650839) (lf 129752774959212) (lf 16577650839) (lf 16577650839)) (node (lf 68727329169461) (lf 1099009161364930670) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 872488965) (lf 3490059) (lf 936830095883141134) (lf 872488965)) (node (lf 11879637129) (lf 1008901984982138926) (lf 11879637129) (lf 11879637129)) (node (lf 1581121) (lf 109962706092076) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1130512367651176462) (lf 1990885) (lf 1990885))) (node (node (lf 24740152582149) (lf 3522869) (lf 1062963871335940118) (lf 24740152582149)) (node (lf 61026184060967) (lf 1135024764781297750) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512009) (lf 7822338320538517733428) (lf 13490512009) (lf 13490512009)) (node (lf 16175145191) (lf 114360216150052) (lf 16175145191) (lf 16175145191))) (node (node (lf 5704687637) (lf 3539297) (lf 1062977069367787624) (lf 5704687637)) (node (lf 64324987412517) (lf 109956397858832) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353737) (lf 138551351017536) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058031) (lf 1044942876092203076) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302559) (lf 548880) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 123155772080156) (lf 12953526453) (lf 12953526453)) (node (lf 1007711) (lf 828747552714588168) (lf 1007711) (lf 1007711)) (node (lf 139104664330421) (lf 8781289765007005958152) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 936857583674245134) (lf 13221601413)) (node (lf 1044936280432230564) (lf 1080971125033140276) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1614019) (lf 131952938975276) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1130494775867523092) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 3440961) (lf 9076861023945032040484) (lf 918828891447050372)) (node (lf 131404458746023) (lf 774704900767711248) (lf 131404458746023) (lf 131404458746023)) (node (lf 99740291179273090748661770) (lf 138550545711156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 1044926383417786406) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563207) (lf 3285391) (lf 2080563207) (lf 2080563207)) (node (lf 103915996881045) (lf 86871887822876) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 123158993305676) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 1130533262130511942) (lf 7584194609) (lf 7584194609))) (node (node (lf 15033680028) (lf 1008895937198424092) (lf 15033680028) (lf 15033680028)) (node (lf 2056381) (lf 8264961087021922041886) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1130538755527983112) (lf 1810525) (lf 1810525)) (node (lf 2023657) (lf 7305703361494888349704) (lf 2023657) (lf 2023657)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 936849887495389204) (lf 9597689991)) (node (lf 59926672416805) (lf 963875884313002048) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 8855337970971087274030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1098963531162615828) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 3457353) (lf 936857585955946544) (lf 96217938911367)) (node (lf 62126769446957) (lf 783720896249823248) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082829) (lf 116560447045686) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824881924623630630956) (lf 138002669371440) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 963870386419851398) (lf 3375485) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 65424633258023) (lf 7822230220953321111580) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416725) (lf 138552827412566) (lf 16443416725) (lf 16443416725)) (node (lf 1085497268139327664) (lf 138005219770486) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88255274414894044026257412) (lf 10940039198) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389140541) (lf 9298113863140357341214) (lf 8389140541) (lf 8389140541)) (node (lf 14832803997) (lf 1130504670935449612) (lf 14832803997) (lf 14832803997)) (node (lf 8389566573) (lf 5534689831825006821388) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 8560081960708442816524) (lf 1597573)) (node (lf 12282290311) (lf 1135014320024813612) (lf 12282290311) (lf 12282290311)) (node (lf 4362592303) (lf 98967589650476) (lf 4362592303) (lf 4362592303)) (node (lf 1843409) (lf 698140415144149006) (lf 1843409) (lf 1843409))) (node (node (lf 80396297311661228071944203) (lf 3457327) (lf 7305703369191469744150) (lf 80396297311661228071944203)) (node (lf 130303739076749) (lf 13690830915) (lf 130303739076749) (lf 130303739076749)) (node (lf 1477220814650114056) (lf 7896026217641687826484) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577781959) (lf 1130534358420930582) (lf 16577781959) (lf 16577781959))) (node (node (lf 82814444134824463330082835) (lf 3359067) (lf 1062963874422947908) (lf 82814444134824463330082835)) (node (lf 3691421747) (lf 1135006070465789968) (lf 3691421747) (lf 3691421747)) (node (lf 43435743043599) (lf 1080969471202017344) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855504637150434525356) (lf 1130533261190987832) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1286173) (lf 107215269134352) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 7896125283639350624284) (lf 1515577) (lf 1515577)) (node (lf 1843415) (lf 1130480481410842632) (lf 1843415) (lf 1843415)) (node (lf 13724936101521842143284) (lf 1130538762775740532) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 8781325797102559870990) (lf 1409392645)) (node (lf 15637733513) (lf 1135014320159031342) (lf 15637733513) (lf 15637733513)) (node (lf 4362543153) (lf 9298077842039919706156) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1130531059349127182) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3506487) (lf 936839992964333604) (lf 42334217805837)) (node (lf 61026049777679) (lf 15033172003) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 1008905279020580916) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145189) (lf 1071946881670430756) (lf 16175145189) (lf 16175145189))) (node (node (lf 99516339626117) (lf 3178857) (lf 1071986467645800556) (lf 99516339626117)) (node (lf 64324987297813) (lf 1135019264605519888) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430984) (lf 117661166649416) (lf 131956429430984) (lf 131956429430984)) (node (lf 131957436268718) (lf 1071964473856475204) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10551960982613777399822) (lf 878296495806578716) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499763) (lf 8264916051025648255006) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 891797947497889800) (lf 1810643) (lf 1810643)) (node (lf 65428660084791) (lf 7305577260705321746440) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 7231862348606289805445) (lf 3490073) (lf 9076861011850404134926) (lf 7231862348606289805445)) (node (lf 1044936280432214152) (lf 12080144436) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1613893) (lf 7527082325669036064814) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1130504671472320532) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3547567) (lf 936857585284857894) (lf 1171471)) (node (lf 8781442908838841073806) (lf 900805692213133328) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 7896071254737473241142) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 1071947981182058534) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650327059) (lf 3195253) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 7527046286976412385308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 14362001486) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107185) (lf 1130537660177088582) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 303139) (lf 10469531676) (lf 303139) (lf 303139)) (node (lf 2056383) (lf 7527136360068471586846) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 666609718919331852) (lf 6510321693) (lf 6510321693)) (node (lf 16443580601) (lf 936856483759947784) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10134610055) (lf 3260709) (lf 936856484565254164) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 12885450816) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 47833655336967) (lf 963865983540903982) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986815079) (lf 747682760361295894) (lf 7986815079) (lf 7986815079))) (node (node (lf 95668115988618) (lf 3457357) (lf 1071971072335527984) (lf 95668115988618)) (node (lf 11216124835161333678124) (lf 918828887084204048) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 121510062301381) (lf 9298167919530025418806) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873069) (lf 1130533260654116912) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3825393673) (lf 3473789) (lf 3825393673) (lf 3825393673)) (node (lf 93696104703966975552176150) (lf 98966515908636) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426781003847) (lf 138554572243056) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896691) (lf 1130534363923857512) (lf 16577896691) (lf 16577896691))) (node (node (lf 12148056197) (lf 878297596391964716) (lf 12148056197) (lf 12148056197)) (node (lf 4094009373) (lf 131951999451166) (lf 4094009373) (lf 4094009373)) (node (lf 9298167940976408625308) (lf 1130512367516958732) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1139548161054572732) (lf 7231790286609372577804) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 9002839847275296391180) (lf 1597575)) (node (lf 127005875364007) (lf 878307492130979886) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228243487) (lf 864785691690139692) (lf 4228243487) (lf 4228243487)) (node (lf 876647) (lf 1130494775464869902) (lf 876647) (lf 876647))) (node (node (lf 13624270987) (lf 3211569) (lf 8560117995003019984918) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 1597518) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 7527136372163099492404) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 792723704772952100) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3539291) (lf 9076843027138708570180) (lf 12013723795)) (node (lf 12148170899) (lf 1135007169977434128) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879339946054) (lf 8855392024062220468288) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1957999) (lf 1098979474550980664) (lf 1957999) (lf 1957999))) (node (node (lf 10478164998020038606860) (lf 13086867472) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362543157) (lf 10469621788) (lf 4362543157) (lf 4362543157)) (node (lf 1745097) (lf 1130484879457419272) (lf 1745097) (lf 1745097)) (node (lf 139104664576213) (lf 7305541231908302716936) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630683653) (lf 3408145) (lf 936845489046159374) (lf 4630683653)) (node (lf 12416491657) (lf 819754099167117364) (lf 12416491657) (lf 12416491657)) (node (lf 12953559225) (lf 8265096202707324796972) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 1098963530759962638) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049483) (lf 3359035) (lf 936849888569131044) (lf 95118293049483)) (node (lf 97318524510351) (lf 1135039058432458864) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638077641) (lf 8265096207105371308084) (lf 15638077641) (lf 15638077641)) (node (lf 16175145161) (lf 828753601303609382) (lf 16175145161) (lf 16175145161))) (node (node (lf 954862087519248530) (lf 3309929) (lf 9076861061328427384936) (lf 954862087519248530)) (node (lf 93091568025198314593222676) (lf 638992) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5704933395) (lf 138551887888456) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946281) (lf 1107993270875504708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12819095695) (lf 878300893853155356) (lf 12819095695) (lf 12819095695)) (node (lf 516147) (lf 8855220868584682405918) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 1044920334828765192) (lf 2056415) (lf 2056415)) (node (lf 16577880247) (lf 6124994647185017716744) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 936838892378947604) (lf 2617319431)) (node (lf 11611234443) (lf 900827140072210486) (lf 11611234443) (lf 11611234443)) (node (lf 97926090784102505085681668) (lf 7084369475098456277038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 1130512368053829652) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863553039) (lf 3260741) (lf 9076861025044543668262) (lf 43433863553039)) (node (lf 1450033) (lf 1008892084880637968) (lf 1450033) (lf 1450033)) (node (lf 12249124504285601153092) (lf 109963377180726) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792478765) (lf 1130538757541249062) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118208171532435) (lf 3162487) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 7895990175650529263644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509879316) (lf 16912449614) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856721) (lf 138004280246376) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1368227) (lf 783715955963707422) (lf 1368227) (lf 1368227)) (node (lf 1400987) (lf 7896125284738862252062) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 738675560435449868) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 1062963870396416008) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 8781541973183208931348) (lf 13355901063)) (node (lf 90673421238057828838834188) (lf 954873083104755784) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127007083520135) (lf 11677581358) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927751) (lf 828747553654112278) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175854093) (lf 3408207) (lf 936856486981173304) (lf 26939175854093)) (node (lf 11879702701) (lf 810743593928343568) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301325) (lf 138550679928886) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104396091621) (lf 1130537658700693552) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 153935386165268) (lf 3178881) (lf 153935386165268) (lf 153935386165268)) (node (lf 135802102669479) (lf 7896026204447548293148) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672278) (lf 85221547401228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880243) (lf 1130538761970434152) (lf 16577880243) (lf 16577880243))) (node (node (lf 125906229502117) (lf 900827139401121836) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 7895990184446622285868) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 1130531059214909452) (lf 6510338079) (lf 6510338079)) (node (lf 8389533761) (lf 8781316788803793485836) (lf 8389533761) (lf 8389533761)))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 936838891842076684) (lf 90119)) (node (lf 10847144912193109418018) (lf 107213927071788) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12685058205) (lf 7084360466799689891884) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 1130537656284774412) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205138888510980100) (lf 3375405) (lf 1107999867475509268) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 954875282128011340) (lf 130303739125901) (lf 130303739125901)) (node (lf 8486466154191170060422) (lf 9298167915131978907694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1130512368188047382) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225005488064806924) (lf 3473749) (lf 1071971072872398904) (lf 1225005488064806924)) (node (lf 132504104607919) (lf 1080959575597105168) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898132676) (lf 7896125303430559924288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 1130512370469748792) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 253979) (lf 107212987154448) (lf 253979) (lf 253979)) (node (lf 135801968320663) (lf 7896071240443822080028) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038151) (lf 137999849668635) (lf 14967038151) (lf 14967038151)) (node (lf 68727329415221) (lf 1108015261108060268) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1597587) (lf 3326217) (lf 1098992667683880972) (lf 1597587)) (node (lf 11208532105) (lf 918841538044854318) (lf 11208532105) (lf 11208532105)) (node (lf 12819292319) (lf 9298023798844391161900) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 882790748645785614) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740152582155) (lf 3391797) (lf 8560172038198548529174) (lf 24740152582155)) (node (lf 26941189349415) (lf 14228414548) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035271) (lf 105565196386356) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621357445551784008) (lf 1130512369127571492) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 5704425491) (lf 3473761) (lf 1098992671576195142) (lf 5704425491)) (node (lf 8929043885775664726162) (lf 1080969471201902608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 123158187999296) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503521126143666798638) (lf 1130512371275055172) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12684861581) (lf 131954482479120) (lf 12684861581) (lf 12684861581)) (node (lf 12953526455) (lf 116558702215196) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 1130494775062216712) (lf 761931) (lf 761931)) (node (lf 16443547829) (lf 7305550239107557474312) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221568645) (lf 3358995) (lf 8781478919489890746382) (lf 13221568645)) (node (lf 15637815433) (lf 963869287243235380) (lf 15637815433) (lf 15637815433)) (node (lf 581699) (lf 9298167914032467279916) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 738675560972320788) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3350935) (lf 1071971071530221604) (lf 112711552966797)) (node (lf 131403384971431) (lf 16912769148) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231115) (lf 123157382692916) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 1130512369261789222) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080563219) (lf 3309933) (lf 2080563219) (lf 2080563219)) (node (lf 101716973625493) (lf 16107044880) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 116561923440716) (lf 14430134419) (lf 14430134419)) (node (lf 7584210993) (lf 1044943975603830854) (lf 7584210993) (lf 7584210993))) (node (node (lf 15101075615) (lf 918841536836894748) (lf 15101075615) (lf 15101075615)) (node (lf 1548467) (lf 7084369466302363254814) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130534357481406472) (lf 2056395) (lf 2056395)) (node (lf 16577896681) (lf 936839991085285384) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 936845489448812564) (lf 2617434119)) (node (lf 1417261) (lf 12214362166) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 7896071250339426730030) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1130533258775068692) (lf 15906676933) (lf 15906676933))) (node (node (lf 81605370723237347941498886) (lf 3227975) (lf 7305793455477668479024) (lf 81605370723237347941498886)) (node (lf 62126769446959) (lf 864777994168942608) (lf 62126769446959) (lf 62126769446959)) (node (lf 12249124504285601103884) (lf 12214452278) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68726792429613) (lf 891809493645049904) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 963857191810515078) (lf 3449251) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 65424767508519) (lf 7084360458003596869660) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832803989) (lf 138552693194836) (lf 14832803989) (lf 14832803989)) (node (lf 1085498367919587504) (lf 134154378502260) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10773348927599370608674) (lf 954852741804097566) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362575925) (lf 1008893184392675358) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 828739301008433164) (lf 15101304989) (lf 15101304989)) (node (lf 2056435) (lf 9076861008551869251592) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 7231916387398939181068) (lf 1138821)) (node (lf 12282355879) (lf 1080958479508570156) (lf 12282355879) (lf 12282355879)) (node (lf 16980091037) (lf 8264952087519248678956) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 666610818430959630) (lf 1843423) (lf 1843423))) (node (node (lf 1138699) (lf 3522861) (lf 7305658333195195957270) (lf 1138699)) (node (lf 130304007577741) (lf 1080976073842098252) (lf 130304007577741) (lf 130304007577741)) (node (lf 40136939708425) (lf 7084369478396991160372) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1130531059885998102) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 3424599) (lf 936857587298123844) (lf 1543675923)) (node (lf 16174817457) (lf 918833285130780688) (lf 16174817457) (lf 16174817457)) (node (lf 8707854107422429315212) (lf 954868679756595264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 1044936276874952760) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1302683) (lf 95668450738192) (lf 1302683) (lf 1302683)) (node (lf 9076626847213796245654) (lf 7822320292945868685340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 130852286586990) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781798484) (lf 1130537662861443182) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 6493929531958414721038) (lf 1409359877)) (node (lf 15637815463) (lf 1008901980485607470) (lf 15637815463) (lf 15637815463)) (node (lf 4362592313) (lf 7822338316140471222316) (lf 4362592313) (lf 4362592313)) (node (lf 1876163) (lf 114359612325902) (lf 1876163) (lf 1876163))) (node (node (lf 24740957921293) (lf 3359031) (lf 1098992668354969622) (lf 24740957921293)) (node (lf 61026184060943) (lf 14362001475) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147913) (lf 8855355988668131672116) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 138002669273124) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801187861) (lf 3162467) (lf 1071984268622545000) (lf 46732801187861)) (node (lf 31339638464533) (lf 1135017065582231568) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 112163608428616) (lf 123159329734856) (lf 123159329734856)) (node (lf 131957436268774) (lf 1130531062973005892) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10551816850382935736334) (lf 1597456) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953526453) (lf 131951865233436) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 1130504670667014152) (lf 680011) (lf 680011)) (node (lf 134705544077493) (lf 5534689829625983565832) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 1062963870799069198) (lf 11074183301)) (node (lf 1044931881714614408) (lf 1135006073083625524) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630403) (lf 138550008840236) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 792718756500865044) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828892453707914) (lf 3473729) (lf 6789194543922755797030) (lf 918828892453707914)) (node (lf 131403384938639) (lf 810733698323546128) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 7379562420672666271798) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1130531060959739942) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691241495) (lf 3482023) (lf 3691241495) (lf 3691241495)) (node (lf 134702859460773) (lf 6641602571436743295004) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158341) (lf 131955086458956) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584161841) (lf 1071965573368102982) (lf 7584161841) (lf 7584161841))) (node (node (lf 123158188507292) (lf 1134996726765027356) (lf 123158188507292) (lf 123158188507292)) (node (lf 1564851) (lf 8855256897381701435422) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 698136016963354636) (lf 6510321749) (lf 6510321749)) (node (lf 16577798329) (lf 936845488643506184) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 8560117993903508357140) (lf 10134560903)) (node (lf 59926672416781) (lf 1008911880586788928) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 109962840309806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1130537656821645332) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 3162443) (lf 8560181059691454447664) (lf 783713206178758790)) (node (lf 62125695672337) (lf 810742494416699408) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886871749) (lf 9298122883533751631926) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 1044931880975925296) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551422750854) (lf 3391869) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 7896017197248293535772) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 9298240000213807661152) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 1062977065811017832) (lf 1990771) (lf 1990771))) (node (node (lf 12148121765) (lf 10603749406) (lf 12148121765) (lf 12148121765)) (node (lf 4094074925) (lf 116558836432926) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 882790748511567884) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 6051198665889813790732) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 9002803818478277361676) (lf 1138823)) (node (lf 15503646887) (lf 11544059948) (lf 15503646887) (lf 15503646887)) (node (lf 4362592287) (lf 7527091331768779194412) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 1130485979371716622) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3506479) (lf 936845489583030294) (lf 9597722763)) (node (lf 130304812884109) (lf 13691805772) (lf 130304812884109) (lf 130304812884109)) (node (lf 12101532526851584983048) (lf 8264961099116549947444) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16577781927) (lf 1130537656955863062) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 3391835) (lf 1071971073677705284) (lf 10134659219)) (node (lf 7717969971) (lf 12080021520) (lf 7717969971) (lf 7717969971)) (node (lf 61029271330887) (lf 1135012667535769664) (lf 61029271330887) (lf 61029271330887)) (node (lf 9298240007368015970476) (lf 1071957876786708536) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10478020865789331144716) (lf 109962102112272) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953558581) (lf 8265060165114212745244) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761481) (lf 698136016694919176) (lf 1761481) (lf 1761481)) (node (lf 16980549875) (lf 5460866824533992112136) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 936838891976294414) (lf 2483134469)) (node (lf 12416589989) (lf 11678277678) (lf 12416589989) (lf 12416589989)) (node (lf 11806208975238779568176) (lf 112161729380396) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 1062934733740933134) (lf 1892547) (lf 1892547))) (node (node (lf 80999653353768227677749252) (lf 3178809) (lf 6789194542823244169252) (lf 80999653353768227677749252)) (node (lf 91276186993368266130636814) (lf 15033720928) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638012101) (lf 1135006070466002996) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 1130537657895387172) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136348821) (lf 3211625) (lf 1099008065410072684) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 13690830864) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1080987069898653896) (lf 9298167929425630068808) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 131957436235950) (lf 1130534361507938372) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10671546511) (lf 783715955829489692) (lf 10671546511) (lf 10671546511)) (node (lf 499755) (lf 94568603549726) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 1130512367248523272) (lf 1810635) (lf 1810635)) (node (lf 1684411689229664310) (lf 936830095480487944) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 1105927) (lf 3375389) (lf 936831195797438484) (lf 1105927)) (node (lf 1400875) (lf 13087703092) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 8264952088618760306734) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 882790749048438804) (lf 7852564549) (lf 7852564549))) (node (node (lf 25839664226315) (lf 3178821) (lf 8560181054193896308774) (lf 25839664226315)) (node (lf 8781505959783715651726) (lf 918820090991050768) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710789) (lf 8265006136212335362102) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 1130534359494672422) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832446984211) (lf 3277173) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759956) (lf 7895981168451274506268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 15033172046) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 1107994370387132486) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 319523) (lf 13087506460) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 9298023791147809767454) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 1130484879725854732) (lf 6241820749) (lf 6241820749)) (node (lf 2007225) (lf 9002893888271801679880) (lf 2007225) (lf 2007225)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 9076680871163843870740) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 13087801408) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217785703672605851654) (lf 1008901980485697582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 1130494776001740822) (lf 7047274567) (lf 7047274567))) (node (node (lf 95668115988614) (lf 3490125) (lf 1107999869354557488) (lf 95668115988614)) (node (lf 11216124826914795126800) (lf 1008900880973791248) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130306155323589) (lf 123157516910646) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 1071953478740197424) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3825377289) (lf 3506557) (lf 3825377289) (lf 3825377289)) (node (lf 93696104730989123407757334) (lf 7084369465202851627036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 137997836312584) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 1099005862830047336) (lf 16443662547) (lf 16443662547))) (node (node (lf 15369412773) (lf 810742501865848876) (lf 15369412773) (lf 15369412773)) (node (lf 8389107757) (lf 138549069316126) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 114359612309516) (lf 1826911) (lf 1826911)) (node (lf 1139548160517701820) (lf 936830095748923404) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 936856484028383244) (lf 1204363)) (node (lf 127005338427527) (lf 900815587817930787) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575607) (lf 7822284272944942678060) (lf 12953575607) (lf 12953575607)) (node (lf 942183) (lf 792718756098211854) (lf 942183) (lf 942183))) (node (node (lf 13624500363) (lf 3244337) (lf 8707691947592964833302) (lf 13624500363)) (node (lf 8707709976289488486540) (lf 963886879429279828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490512069) (lf 864790089736650804) (lf 13490512069) (lf 13490512069)) (node (lf 1621357445551800420) (lf 828752501791981604) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 14161207443) (lf 3318163) (lf 9076861041537218084932) (lf 14161207443)) (node (lf 16308936883) (lf 12214255632) (lf 16308936883) (lf 16308936883)) (node (lf 12322848423038629232654) (lf 116561118134336) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856700463) (lf 1130537659237564472) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 85837127663780156267462668) (lf 116559171977232) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1405158271937331252) (lf 7896161312436369653788) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1843401) (lf 698140414741495816) (lf 1843401) (lf 1843401)) (node (lf 16980549861) (lf 936825697433911304) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630814725) (lf 3440913) (lf 8560081961807954444302) (lf 4630814725)) (node (lf 15637880997) (lf 864790095440904244) (lf 15637880997) (lf 15637880997)) (node (lf 12953559217) (lf 8855392013067104190508) (lf 12953559217) (lf 12953559217)) (node (lf 1925283) (lf 1130537656418992142) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093899) (lf 3391803) (lf 936856485638996004) (lf 112710479093899)) (node (lf 97318524477583) (lf 1135039060579942512) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399305) (lf 9298113875234985246772) (lf 14027399305) (lf 14027399305)) (node (lf 1974505) (lf 1130504672680280102) (lf 1974505) (lf 1974505))) (node (node (lf 954862087049461892) (lf 3342697) (lf 9076870070726705397868) (lf 954862087049461892)) (node (lf 134702591025331) (lf 1135023662652096528) (lf 134702591025331) (lf 134702591025331)) (node (lf 7718232147) (lf 1008918473160114252) (lf 7718232147) (lf 7718232147)) (node (lf 7584211053) (lf 1130538759554515012) (lf 7584211053) (lf 7584211053))) (node (node (lf 14966579343) (lf 819744752848519196) (lf 14966579343) (lf 14966579343)) (node (lf 516139) (lf 95668115193886) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 1130531058946473992) (lf 1826971) (lf 1826971)) (node (lf 16577781975) (lf 7305586267904576503816) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 7305658332095684329492) (lf 4764803079)) (node (lf 15772000427) (lf 963870386754863158) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 7379517380278345973806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 114359612375060) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750411) (lf 3293509) (lf 936849889374437424) (lf 25840603750411)) (node (lf 35737416622125) (lf 1080949679992307728) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249052438445024641036) (lf 7896125297933001785398) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 59930564993069) (lf 828759098861748272) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 100615985488007) (lf 3252619) (lf 100615985488007) (lf 100615985488007)) (node (lf 1499191) (lf 8264925057125391384604) (lf 1499191) (lf 1499191)) (node (lf 12544308434414017740820) (lf 117661971955796) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057856689) (lf 129756331991148) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1400995) (lf 810737553727979550) (lf 1400995) (lf 1400995)) (node (lf 2056363) (lf 8265060166213724373022) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 747682759690207244) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 1071971069651173384) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 1044949472692207636) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 963880282359513160) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127008023044231) (lf 8265096203806836424750) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 1130504671606538262) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175854089) (lf 3457359) (lf 9076680890955053170744) (lf 26939175854089)) (node (lf 106114751783085) (lf 864786790262095888) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323533) (lf 7822320312737077985344) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823949) (lf 1130538758212337712) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 153935386165256) (lf 3244417) (lf 153935386165256) (lf 153935386165256)) (node (lf 100617327796375) (lf 8264961085922410414108) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419007622332438) (lf 85221681618958) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16309182643) (lf 1071986464089030764) (lf 16309182643) (lf 16309182643))) (node (node (lf 125906229436549) (lf 918828887084204067) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559213) (lf 8264925065921484406828) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 1062934733606715404) (lf 6376054863) (lf 6376054863)) (node (lf 8389402689) (lf 9002677717688710758412) (lf 8389402689) (lf 8389402689)))))))
set_option maxRecDepth 524288 in
private def p39792 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42e2968c2ab04114b3e15280f8a59b23a49598208a59709bc80352c983424b1e024920ea4bf42d40eb925f258a090c85c82ab0e964a4c10452c5a4be42d484590bd06ca4b1493e524383ae490a962c74925274a4c44252c38ad211b2960c56b02750a36146828107c54afe0a98478a57b035c00552bb892600cc2229275126e05d40bb896b2116417446c81a108c2153490752b982ea422a95bc8c711d54ad600680190ada0d2c09f52b3923e220a958c6490d454abe34787c5255b18ec39c52ab8d464904954d21d12694a9e1568208a54b40dc951c1b702d14a8685c80ff249240da94fc07f23494a763ba866b0c894a6e3358569244d1cde2268736a533012494bc1a1249d4a561b7927ca527231c49f869ea523122c24f86a30c9a42fa947c031005a401a946c6810aee11e2945c91f10490e4634a8073090d0e3e1c783cf07214a260209256a50f0184048800aa4270754909527d83ae49f2942c1d706ce082c91786a49073257c41c52838b16121a940c011001a059293fc00d02cd49f633c8067041549ee227848086bb01e4242435986ba0f1c1ac52798b1212020b6c3ed07ce0fa4609416982da00640b4471b822e04e238bc71b0c561c5a93bc9751117253c445488f91aa223a93ac6770d45490e43d88e304120374921527384b20ae2938c66f040149be3668730a4db025c064526b81664092934c4250711499e08b8166a4cb18a43158730a4c7037438f9050a4c3231c49f4345868a04e28bcc66722f1497e33b867921a907a60ea803704e607a292ec117027d496e09b8356a4b3025c0775257812e0332878d0f321ea1cf487852238786488c4b6525583ba494e34b822089cf108427348b392ce22ca928c6350f61493e04b80caa49b064c0c680caa49725ac4aa5249812e03c2923c1df04ba00a2916c05f245949161b3820aa4871a14920c44708ed48fe223806b08f148f643a8957929a255a91dc3cb07ba0a6291cc051027548de0ee86930c89435e02e805f21ad48d639a881e8b0b047c2c2854a90e3021c438896b104148ce4af889ea4631a84104922f8e6a24d244dc969113548b62238477010e238c4b4881ea37f00648df522b9e3e0cbc737522992e624164b38904a44f113425c804708d9489632287e70ef6172a911c97b11794886222845ea43f00dc01f8ff4a43b25a4471521b8b761724284521983aa07a290bc06f0119485616887328eef1f9c3bb85caa4270cbc327803b03d548463d687f4a41f045c09d40d3898e174426f40cf819e003c069520d830e106c0a781b2a417061c20e80e30369482635e85290ed9139e12d82ff05ad138627085a709cd481e300818702a206c4902c57d2407205443352019a4e35c43fe8d728fef17bc3fb4143860e1d9a09ec13d0022050a8ffc05108d12036005880d101547ee03e91faa3fb2494428c96710a147ee227858f0d2a12228fcc66108cd47de3a286730d4947d632781e8a387113c8e151f38eb603da8f8c589090d47be33987430d49026e04d82c501dd47b620081cca3d71ee430c86a2a3d306dc8f3c167237f007c0784009801200048df51e586460f8a8f1c31b071547860db91e101dd22e68e688b8a3c3007c0b351df92d224d28ddc18d2375477608b816aa393113c8e451db887e0f8a8ecc44d03b6014c01446138c2613d429749598cce1404233494992d22522408c81112b1475e71d8e390b9547568e68936a3a719bc029846aa3a3247c46f51cf836e059400f80eea39b25ac43851cb836e03d28e4c58b094a120a8e3c4a7238b1a2c8db51c38b16129424351c1822e46a60278351027d21e60db91a89027204c43c40a1832602828dfc64d0d4645f423051bd816202cc5ac51bb8b960f340d551b9889e120a8dbc44f090946d634c82d2a34b113c8d251b3868619b43bc87b0a36307c401451af803e05ba8ccc4210885218e8cc8862a35b147c8d5c81710d146a6078801f02c9469e366872ea34b1a6424251a383ba08828d0c3fd0885467e08e8164a33b045c0b2519b832a074a47dc8fb233325ec4905197832a07328cac44f0911464e2278699091146460ee86990441463e46d883392be20ca8c6c97b11f525164af8944915b178c284481b903622b28c5c95f12fd46263f287f6a30f25ac46c490d92f6243247fc8431245205e40b88fe911325c44444815902a243a489c913125622d28c2c3030885460e46f891f10ed46061ff916aa2ff22a44b3885aa2fb23644b58936a2f7063c0c980f0a2f31b3438951779152259c4b9517584b60b4a386c25b0e1a07cc14d51738c6a18ec39751718c5218ac397516f87ae0b6a8b6c1df03c20f8a8b5c25b053d45a643d896911ad459e1e482d2903b2074457837290b3232c421c97110b1206640c8842a2cb07bc2028298a2c70cec8b0c8cb114f25c4453515f88a2114c2e544ed89da172a8aec3f70bc2452a8adc5390af9456603e8484a2af1b8c13d515586362cb612d840507c52ba60c285e1033524be59680e315d11cde335846c8e6b25a443d40f78e6a18cc39b40f581ea005c07b48d39036234a44cc81b11312026404892f0c4d22564a78894912325ec448496f92e225ba8a9c8c922a325ec431486b925621aa8a7c4050535453640c885ea2970614057819d2293041c8a3c85912e220f28a2c4cf0a0d450e36b83dd0b95) (ReplayFast.packedGroup 6 0x417495a90c90ee24d443dc5353889e01f42c78486a6a315cc2405349a18622dc345844f26920bea99fd0c3116e1a2c22782fb09164cfc85a52b9916e430c34582fb0916113c95c934f80e612129a6c48b09094ae685e8fc3116e4d0403e92b8a693122c93c5341916e0bec24591c521854cfe03f8484916f430c99f8fc3116e092485e48b7916e4cfc7e18071216a01bc845836521821a1402b90c30f9a1f4c86590c90aee1dc43dc8961129a2204996533fa1820bec861848f217e1f64415933ea63b10b40e5494392d6250a45bd0c30fb242f486090c326823f0c45b8247217122de86187d321921f3486582fb091622dc9a490b4916f10d403583670f9e21ec4b488b7073e0ccc98e534b8cae155c3c95349846a430a9a3c969106d252e4af894aa64f09bc32984db264d4d1604880e4a687226c17b5301a60241729a0d0bd05f6430c24790bf25a620ae330882aa67f4b4c85e495b910a1e4c463895aa67b06dc0b348e780d6239a99dc0fd09e2401a99cd0bf25b7011c04652d382ee4172415c56b105522f64bd88bd0785255684584b7a17a12ae0ba8fc285f7430c17d84b712aa01e481b80731f8601f4845807f216a015c00e92d309561a2c07f92db104a247c44192d10d0649e4865495580e63f0c03e8954a66f1fb461a5335a56e489c85f44b7a1860bec3ec84b6a5a3075c96852f5818e04ea3dac1a1200d12de8608057096e01bc03890b521161f3495990ca896f43047e190bd088e015c3da895500f601d485a90370f9a1f4c97a90cb219203ec3e79007261e191c32b8651217e431425b8502a667197436687510e294b7695b92dca66319f428d9240a65f10241a9532d86ca1b12995c4c101191a0696a919c85f70bec7e190c30d02113c34584af09094c0e3dc930311094ca63e1838e8d030bec7e190c30492430434090bca63b417498dc04301191a063e687d3219643243408771046a42d403583670f9e4c5644288c712ca1eda988c44d08d9239e36287cf06be4c44865483981ce20e4473489b913621ea278c04101190bee86182fb259613c28d7d1af01dd4ba61b2820a89e34ba427890c0a61714142374503889a013498a44f189e205d40bb908b20ba045c95b92c9200e03ec98e9037216a06dc28181670b1a432a95bc56b0ada4c2c85f5245875a072a278d2e909e24c6a3e7c1d7248913c6223805f0f9a432c27890b506ce1b143da8503261e40dc07d900689e308bc278450380ba0d9c95986c52116221495b92e689e342e4080900701fe40dc36186b109e21f3c11990cb216a0174281932889e31ac4361808304961f3486584f1265346dc86053278d8e1bba992c1a101954c8e0d081caa6431a2c22784ab25054c7e0db80f0a63b040411790b8a6374b2c860530d8c6e18e401452e7836e1a0402f844708f215cc8f352b3888e0dbc94686c525434acc474450383ae1a0498d88e9123e220c362820906be0dbc15291cf211513c60ee805f1d5e3aac85c80ff020240dc8038097263623944b588d925ce00ac019802f217e417422688a10052140c278811b0b9606fc95052e7888e4c34973531b888e4a348459319836e492298bc44f0cba013425093158a0a11aa989c50309e2172a988c58d02d549660db9258a61f21f44b588d9261b05d40bb908b20ba045c02481a125ba04ea94bc2a501e547c62278689095647c24aad2b92179228602480ff252e40da30dc1a10092032a17dd0c305f6186c30b87cd2196228485a895525d31f6485e495580ba0d9c974820a91434b9c34688a112aa4302985c6572191228602f868d03ba1f34865930b218a186430b87b5010e209c4508824a61719443e990c887030e041c283e2a61340dc0bb905d260f06dc93353058ea249ba981c8c712c924c64b589310c4d4c060b8908a9023204446f52ff80a2497297ec09701e50a0602481a101320a0406442fba1864b2c17d52fb83ae0174922c68324894be63668714a5ef1114019846085f7430c86082fb216a4bd602f87b50f9a1f6404390cb217a20941b3891f11061b12979d1dd21154bc62b992ef86be05aa17dc2fb21864b9c34681dd2182017c3da87cd0fa6021c86590c9104e209434087711143231c48f896511421edc1af8221045e1afc15290b9086a0be43a391a7218d4bb63a891a69057113441552eb8ea21cca974c87b12d2207c3da808685f7430c96582faa5cf08cc85e52e59086219296fc26307c54b5e0eb868306de082a965c68b12ab113c255848485f7431486182fb218120ae02892d68d8b075c342820a86fb20ac04a42fb80be1ed40438825123e228441388c711d620844b58955088e1b1485a837d21964a348458233217a1f4c86487710fda1e3c3c8854d06520ccc82e822f022e42e409f84350e9a012496582faa5bb15342b58461217d0df602f87b5010e209448f88a10d8a42d496f908b25ba0df40ba90bca5c725c4970c9230c194b7634681dd044208bc11982a521724b7485e52df8d1a07741198387217a088411782a521724b763a692d9886a0be2362c05f0f6a021c3e686c48f6b00ac019802f25b11b16865868503ae111c4108827104a25ac463891f126223ac4418479041608243da82a50c4e1b1436390c70d0e1ce296dc08702e200ac01992d9a0ba42fc2b5844d0cc24b5e25b846ca5ab06dc81b52d3848a)) (q (ReplayFast.packedGroup 6 0x485c84551598f661f6a487c03d088e24dc49a896b12d22364471845f08c211e423b85550aa217fc26385b3121e15f27e1c7cf104b48bc35144b780de47a2240c03d05f6193433b84470d4624dc4b588d908c2155c3e490c881373f0c17d84890916124c24890bf2182113404d805700ba016c85a908b0d324a0a04dcfc305f6122424990bf089a1244860848b013642e425b91590ad6014423686290cd6432424085730b12162c865908b0cea20943b887b912c22534440927d2599456625b8fc305f6122424990bf089a1244860848b013642e48ac858b00fa08ac24390b50ce21a448639243110a231c49f87d72192192c93cc7430d3d490e226807d090e1a4486381d70ce2082c104835f056a4a928acd3011f85255634a9278896f3f0c17d8489092642fc22684912182122c4aa856b00a211b431484b722b147ae03f91b692ab42f49698fc2920725c4481485990b210da255c7770b96047c2a54489813642e47e182fb095612242b985890b16432c845805b02ea42f441291eb259920961b792cc8913026c85c8fc30912209402e92cc904b1224255809b21723f0c17d92b7211601f44128955219619d4921905d005e021c8f490370fae432432586a3126a25a443d92910d321a4485a90c703ae0ad41045291a486417403e844f090e08ac85a81d705f6127c94890bf126e24d4222864d12d625a446c880b10f6118410481272579490e03e82fb23ba0d7c1bd90b503ae490c10548df880e074a412c4ab256e422c03e844f05f6209c41288df118e247c85a893f1106075c33c820b06be05ac00886a32522191c325864d21924b0c85f52bb888a118295bc48905f6237c85a867912aa432c94a9243910a231c49f92430d4525563e8848891bf4d5c24446818e861a82244cfc3217a122402b805b00b24c24845448985f642f495b90cb0cea12ac4aa84890d321a4485a90c70e864a12244c4ab00fa4adc8658489089e3f0c2438177093e417485f9267006606dc46f8681206d4ade04d90b91f864adc02e805b00b242d48459037057e494a95bc4ab0d2a12247e182fb02ee05d482e908b00fa4d4c08b9267093e05ac0db90bf06be0e1c81b84450c9a00cc85a935503ae19e4987820a891312ac227809b21723f0c17d88270912231c02b805d00b6016449f90b5211640dc34c82bf090e494c95d44898956113c04d90b905f6209c41288c7123e24fc441848900fa4adc86586750f9e4a4485a8699090d4ade17d869526a64a443398679218e4adc85a52d583ae082a244c825123e220c41388c7127e12ac22782fb2116259485a807f0d32122424392bba19619d4948496583ae19e49744489891212ae7e182fb2182111c33b805f095625942b9847911d2247c49e92752487192c3eb90c892cb43047e1805f2576432c9a7908b26b242d49ad89651f86017c0b4924311d2247c49e930b26aa4b52921cfc300be0bec33b92e7206e4d54985893512d2490c0438033005e42fc82e856b25914c2e17d88a124ea432432690bf0ad20134985496585f619dc1af86c5110a231c49f896524ea18643db535ba6b242d40eb90c11f86017c17d8677088e209c41288c7123e23ac49f888308ee1a94104873b054a1c7c07b90c6a6b343042559357813608ac85c52e780ea4b9a9a7d2bb219643042558fc300be026c85c92b3259b08ac85a52bba1821f4425552b78582494a4b1c1d726620ad49664681a5924d52255d0bd1f86017c17d8677088e1a7412892bb0ae611e447488e3123e25a449e8963103e12ac845858d00f6432c0bb927520ba186495b87b925920d7c9aa8680a5770bec34e8251217a3f0c02f809b2172255403d934f118e209c0bb905d24ce06dc81b935500924b242b592b7257642fa9aad007251e4d4607d8086a69f01ec0ee82fb0cee23ac49f8965269e494c86592750d4a18649a882210d261d0c863535186be1eda929c07b03ba0e1c929534f857e0b0481b9331218d4c2e22682fb0cee49d49588647261643128f5c67903ae082c44288c7127e25948f5534d834204e2244c695089e1222953c1d7254d122603f8488a69316cc487c90f12ce246299fc67925a14bce32686730e8a1a8295ac74f0d49467e08080869d574b8c48148a18c9649d2242c74f05f5026e7e182fb05ba1a7412782550fa21f5c1d590cb21921d3c33a864b0d3e24d449e8969123e238c412809b2182113c03f8699269a01fc34c844f05f6432c33a864b0e9e1a7c450859709092286227893712d6236417d864b090e127c85f8445006611842ab905d1142016c979409b85f619d4223849100be11e49468573211601ec0b5811701364172165c28707c5026e02f82fb09220dec03d8eaf1d5600bc04380ff020240dc80381b7239e467c04d82cb07c6069c21e81ca914300cc17d864d088a24dc49e896b123e2364412845f010e135408088a1200d464e03f919291bf0bec33a849f217e111424592dd11be247c49e9290a4c3209c93086a0a187498441348b78c921d2c35042fba18622dc345844f05f6122c95a934f1f854ad686188b70d16113c17d848b22b24ad499f836f2692432a9a0c8850c4e231c499532180fa4c822b2c5650b954ae6227934ca2b3456484552b5a67e075c02e934921961a0c1058885118e259417d848b218622dc34592b9089e4d0403e908b02e2) (q (ReplayFast.packedGroup 6 0x7aa0cec1850339067e0c2819e832f06140cb4199830a066222dc44508b51176222845c88c7111423141b3830e06ca0d8c187036108360eb820c840b075c1024479888e11e2104c1d70411081e0eb82068e1b0bf4386482d91aa20b2436c8d510d9218646a8860908b235442248079256201a47bc92b125123d64958908918f24ac47b48559256215218cc8c70631209e4638826901f247c40748e9923e23a241ac91f106923c64a788f491db253c4764841929e21023b9c9670ee522a64b388a8909725c4425484792e2211a414c97110510df64b8837c91df25c447848a392f6228a08ac97b022902564bd8094915f25ec45743fb929a0fea462c94d1301230e4a68960906325ac41844cd92d21332005c96900151dce4a887728d97250436546279266189a2d9c91d0b65230648c85b2917f246c2d948a3922a16ca425c9170b65133647784cc87f723141fd43c391860f0a424c8c10785211e45f83c28633228c18c4115908e0452416c84b022920a64248114812b20a404a4807905a0252005c8070015203e407800a92bf18ec389495d8d2249ea4acc06526611b1603586c486bb113c1ae458583b649c20f4c65503d1114e2298584927f00ec90f47f78fca1fda473c6032415227e22691fe910b01f48e44825889a2562405c44d23f11fe603e91c28243064409047818fce1e02132c1df04c9134e22884d2835706340d5420183b60802234c44d08d111be226846e8daf1fa436b47f58fca1fd23f9c7e50fe51fc63f287f0890f113c243432783c20c9a2a5c4530a9507060c781c08aa31f943fc446b889a11aa233c44d08cd140e34a9352890301fc8c842fb889a474a151c4f908d508861eb83d10715026e17d90c1044201ac85a8065206e026c151806f090221e4241c163041e03d2240c09b05f643041108065206e12dc15142fb813612b4227809b054601bc2c58482841719e40eb882504150a8e04d908b05f601c424090bd02e6417498d908b0136122c256850300d2430214ec29d07920a8a240c09b04620bee84590b51016026c033822105f619e41c890cb06de120485c927d110a231c49f809b0aa20bec34f8745113e431a471c0730119202e84590b500ce140c24590b5217a026c033822100e6202c42f90c690170d9417d86790aa249f444288c7127e49e2312c937126a25ac4b4880b12ba002c31287b8852f0a5c1f148d9834222ee09c87b5803e0322281c09b04420bec2a88391219619d4281889f218e1ed485a92312599227e256887b80e6217e34891b68f6b12b403991a48a070bec04d82210722432c33a84ad0aa201cc85e8fc3234a42d21c8c4ad089e16241c844858d9a1c42240c243013511b60d681d0870b19dc97891df24e9088604d8385048642e4236822120b911de3338502844311dc245809b05f6430424690bf008e485c845810f04420bec04d90c108ee123485f80470916154410181d70cee111c046806d206e0aac92f8209218a21f4333850312d6401c4058035250d11b611082fb2172026c8608477091a42fc023844d091615440eb86770d3a15ac23686290c56199c862874b0d3e24d44b4887b04120a9415690c70eda1cca23bc09b070a4b3404d84772116154411081d705f6430433b844724ea24d44b4887b11c6082423c82ab0ae612dc81b44778aa2088417d90c108c3075c33b844724ea24d44b4887b11c64afc105445f884a45521c2c2210406430404d82fb217a0e14245848d217e011c22f905d02e647a222fc09b008e11342a882fb0ad611b433390c526164b121c2c2fb044242f42a890c10cee026c7568ea90f6a3f0c93a905d126a05cc4b4908b121e21ec03788e7217e004425c808c84430bec860809b216a01c4110848b091a4ce217cc85f078624ac4614221a16a11dc11082310135088604d92e720ba4b4c85e809b00e2077417d90c10cee111c16e9275126e24d449c893b12d625a44af894d11b2238c44f88bb08f215cc24086970f92121421a85552116054c1cf832905f20a94110838508be42fc25c931a88bf0ca4969809b08be04f42ce92dd09e200e4803445fa1920bec34e8eaf034a068c0d087f50886401c01c846108be1e3426d8d29218a1dac41bc6cd0e710be696982f90135155608b930e89030bec8608677088e417496990bd24ea24d44b488e308f215cc49d894d1176026c02180710d3a432c946908b022e05ac1af87db086a15b41cf8329027d11de04d90b50462026c03890c105f642f40b9908b0aa211dc92983870b1a0a94116848102d249d485c90bf035a06dc49a84b9206e25a4278933b106e4d14803455181360bec325864d21924a6c85f447781364b9c85e82fb218219dc223809b0d3a3ab475487db086a1d3c94d86a5217e24dc49a89390c9a00f44b5896912be2364471897f08c2117c23c84770aaa154426385ff0b66245c9718802a69f231c442533588520742978c1d7088e21ec471820b25e211e2987c38702d54c2e0219216a613010c980c07101191ed6969809b05f619dc351893512d221ec4b2908b00de045c47342f985ea0be498d84b90b3a42fc09e87b525d300e4059845ea5cf08b485c52d381360bec323864d26694b3612190b8a587011c95ec06d01194ade00780f2a463075c156874524614a9691786a0a52323a448f9283927a490e3a786a0a3d3) (ReplayFast.packedGroup 6 0x92489e496582ae0104260910d12ca43e4943801700e201b486e905520ba21f48e69139097e08f48669243091a447c27c8469019a15ac133908900762422921c96521f24d6c943807121ba01b482a905d0e6a24d4921528782ae0104973808c82af1304886896521f240a494390b3047a092411890cd227a437413580370cf2019c484886f0e6a4b4482a806d264e122c256815722554c9e260910d046243744b290f9250e42cc0338249227a19e411e90cd205200dc135890910de1cd4968905500da082415292e9a56e0232943d029098244344b290f9047a092411890cd227a4374327867926aa21bc39a905d20aa44e425f928725c7221489552dba44245f435052c380e213c2260d2c321ba4b6c89e84c125c61a1497452e3a64e4b8a9aac03704d64862993d327219a196432d9354a64f4b6c120913ca5c74b6c89e92c321ba4b8c85992f110fa4734993824121994c9e96d913d264e447c94d882b22824224199935ea64f259487c803f26c607ac90c908906520cc41359141205215b48ef52e3a5b644f44b290f925864374990912b00d64c9c82a92d110fa47349b0911f048243349b1803f211207ac021811725c54d8e01e832f03d54d8696d913d253620ac8a0908904820ccc866935f807607aa993d2db227a4c8489584c125864374943c06b00de259487c808d001e00ac0228041219a40a41359219250e21ba978c06706ca4b5296dc96521f24b0c86e867925b644ac03984ad264e4d6c34f89350e6a4bc403390b326bb162c860535b8c9a192c9aad11f25364502978c67904120ab497852dba586437433c896521f201ac9aa911f253612e48a0864b25b64d6639a893526af1d3c34f5355a586437403586791f0a3e24326848d24ea082c1b290b3121e01bc1c2811721114b0e97392c2a613241446052c3844e4334961832f26124222961c235227a4c040238045223e4334326807126a64b0c8d2912aa6a700fc24681eb23aa49d2961c48b095a12e4895911f24ea00fc9618936a68b10148b5533fa39a24dc350533b91c2204c0f553398c9a447a998c935243a4a5c2b98478a65b08cc88653278e8a4bc2987c1a103994b7627c9138a5a744e488f866105454afe022808ca307196c90c91832575051e0a3800aa5670f4414f4965a566090c886896525ba42241238239227a433433c92130c9e4b4a4b2d2bf20aa018c96e90892272090c886930f223e00f411c90cd0cb60cbc0f5886f0e6a091c89e867912ca123410490b322560ad43fc8691227d4c3e987823921994c3e96e90890916090c886929b22820ccc95f905500c600ec32c81eb10de1cd496d824722794b6e96d896500de42ca978c85f227d4ba6895807323894b7696e912b00e612b498d52dda57e41540328043045a4374973931b048601bc1238239221a42cc89e90cd122a193c43e91cd258a123489c911f218a15ac8a08469066213e40f5803720514b161b2820aa58747340f552bf80da091c121913d221a4b0c88f92e9257e123489c912b26364224442817321654afe97492c3223e08e48668247227a4afc81480370c9e090c886822d25ba4b1402191390e764224909887723a24884977c4d50a614ba604592dca58712e496152e7897e44e296ed2dd22714b8e1948331228215b409f52dd80da4ad2969d1cd126e1a8a962c0370c9e437433c910d200e44e449b8935230e473495d921303d61534844832900864b14966c01f027d4b16021806d251a44ac254808ca57f44e40368041256b12fc04652b3845a4372955c743227d4a8627c8536a53b0b0c97e451191620dca285c50b0b6e144294bc735251a1b1400f92ee82af1a1403581d7088e1cd490e928d0d8a11e4047815700154a36342806b250f1cd494b8208a50b0b3c93ec6932345159e213838c8acb159c2b25279865204f28ffc7970c890a1e14386d123fd49c620f8442907301944ac82af1071497e18d8352a4a7098c3225231885a11b290fc56f08dd484633b864d2555482e3198710a3ff02641324297850e0a5a8c7c653012200e413780bb231e48828fcc60b039947d62f287f0a3d3019c4b251e19146215a8efc1a10279474e2a692c8a39f1b3448d4133826604828e4c64b0d45470e22183c70711464632b92baa2af4b549508478a2ab183c0e0514b82a611e28a1c56b2621432e0e583090191432632689668f2b0f141c946518ca21fb43ca50c7863a0482353c86d0b651a9635386170d4900d6087803501222032862c56f0e6d430603991b8a17f01cc4b850bd89a2028285ccea51d4e172a85ad0070c9a00f449b91872575422e33b9240a0bb018c99f50378cf20822803c64d0d413f0e34884869d5f4a843624ead8cce11aa754c6bb0f9a1f4c3c0864493031a1c8d3497f86be05a24bdc699090d25c634584868957457c255496b8cf24a124b4c3f52295236602488d892cf19e49184963888a4ba24b0c6792569254633c8fc2929f19f44b1494d80ea473a4a0c07523c121e603a887892671fa48a1492b87ee455a151c44d0545155603d85549253016499f491f8e824c9a48ec05d25a1246e226929c923301ac9594917888e4a3248ac06b26590d1608c8344921307548fa48d58fca48420cdc185033506be0c381ae836b061c0da47ef8fbe1fba0f3c1d503cd07b60ea81ec83cb07540f241eb83aa)))) (q (q (ReplayFast.packedGroup 6 0x13a40ab8fe7098240a4016913f0ce6129427a84fd223e185429a852f0e76135496d4587a2fa488227ac0e7227a193c0ab8fe700b613a42609029005a44fc3399319010d13a627a84e9216513d6073913d02ae3f9c89c849125c513a624580e7227a055c7f39139092244ac249911f1f163e1c0b890890ad6185444f85a109d213d42c1c5870b06172a27ec1571fce3e2c7c380fb20aa01e430a91b90c2614bc2c3858309d2172a260c0e7227a055c7f384fd0916124424991392256447c02684f9255611a4314856b0ff2130227ec0e7227a13f4866864f227e19cc487871b26334a2c49e8680921f055c7f3805700b60164859931920a91c6e073913d09fa4334327936f121e44ac89f81571fce021c38d90f901fe259c82a913921ba01e434c90b5894a46da38dd13901ce44f427e90cd0c9e4dbc487912b227e19cc9b190b326c24aac88f871b2112129430a858b0b4215343a190b48e3701240d092c90e361534194933b25754d8e0ab8fe702e205d4844910d0342185422081d2a6c318a43fc44fda6de055c7f384fd21124d8482a805926c6021c0bb80ff2703443411b90f8a6c74d8482a890f225644fc073913d0ce64a2c9c0893d21f21d1480386a1223e191c9b1536189fa4224487912b00f24924992c1571fce05c49b044fd921e44ac9c190550096113c0ed8079012e00a408d8f8b1f0e44e492484ed812e4c940df84fd09d94e0e025936f270a4e0c87c538582ae3f9c02c913f01ce44f43398745055e03fc0438823251648cc49e82f7200e1a84133911f0c9616141a89140a7073e2c7c3828903420a0446c834d06824b4c1f190b3087606e40e5538182ae3f9c02c80e7227a44fc40f8735044643749bec2b5206d4dbe487912b02ae3f9c0188033219a447c3379363a2724aae24e82a2a1970d1c09c490f82ae3f9c02f913f01ce44f43398f851f12432c0268049223e422432692ab0d4205c448752ab81ce4aac89e50cb82ae3f9c02f913f01ce44f433990cb20aa253c4ac851b21ba23a449e9363245a03fc87c8223219a193c3515363a6c644e29b4c64d117d4d8e0ab8fe7006200cc866911f248719bc25882a2a197025c0ab8fe7219600cc017911f21124b7499250cba196447c89c84b10c2a13e429750cba27e039c89e86730c9a432c8c389370d01432e04b80e7227a193491084d5264a4224073913d0c9a055c7f3805f227e19cc7c28f8902e2243c34040e7a27212f4073445d80ea4c7a073c1571fce432c87c924322720404814936f223e00cc073932722564da422e804b219a196c9b1922109aa4e029b1c04b219a003404b88d711c24a34409936321b911760ab8fe7219643e49219139020240a49b7911f0066039c993912b26d244fc33e805f26fa4374156820910fa220c8c388e908f215cc9c084d508ba153430a85a0a7031854297537d82ae3f9c9b7911f00664c9c8959369012e01dc11490cd0cb64d8c43b91d124421354078924f038a14ba9b1c65b02ae3f9c01981eb24320ca413388d921124d8c996536f8cc212cc1515243a19643e489f81571fce4dbc895805f26fa4da42479029223e00b441590892486208440f91cd0e6a4a9c86e8229219a09ac0f2832f2659490e0ab8fe7205200b49bd9242a6fb44fc9b7912b0cfa055c7f3805f219643e49be911f0cc24e0486e82ad041244e444184b325160a8c043802d20514e069be911f26de44ac0ab8fe700be432c11491390cc212cc151902921f2055c7f390cd0062021c41091cd04d64d540f2865904664504886832f21124dfe02890c485470134151537da27e4dbc895867d02ae3f9c02f90cb21f23e147c48033245a021c28985171042207c8c391cd0e6a4874953847921ba08a4866865b26aa22fe95d92210bae14e427188f1117d4dbe9b780e6a54f19fc95340e781ce41529bcc5732329039e07392438fb24432073c1571fce039c019802f223e20ac84440e781ce40a40ab8fe7219643e407f913f055e01649bd881f243a25249bc912b24861d1c3935379a6d225629b8c67f12391ca619893708e4f1c9c30e8728a4874de4253913881cf055c7f390cb21f203fc89f82af00b200b4048937b103e4d1c073851b26f2490c89c537b82ae3f9c043817502ee42cc8449321105644ac247911ea6f3055c7f39379227d4dae0ba90b2a1974dac86553798a3605d489590b326ef01f48e2536fa64e44e29b5c48b22721d8c9b350cba27e08bc86e867f048a443411d90cd02ae3f9c8659029005a4dac89c876326be41549b788d702ee422425e8615105614dc88f84d526eb196c910536f8e6a0824978936ea64f1a2c993535f8cfe00b407d935ea6e705dc88653718cb207aa9b7c2a5239642ca36bc4cf0dad4db618d838ca6d7055c7f3805d045e4372921c4a72255432e89f81571fce0914117910d21ba01740ba8177219642cc8449055264201248959243129d4da60ab8fe72486123c026911ea6cf185429a536583420322865c09702ae3f9c0ba8177216642240db80490342432a9b0c1b721654d7e15a935b810e48d410444c1898242ca993c4a706b94b9e0b890b2a5a7055c7f3817502e244341a39088a50f471c89c524382ae3f9c245848f25a5259630581d2898305c4844415782ae13048958073095a13c2260c4c1221a259433b924292cb130488689652487) (q (ReplayFast.packedGroup 6 0x5c49a69088858702e404b804b1f163e1c98f80f121664c949699089034213b408d8138829702e40ab8fe7046e088c88690dd02ea05dc859908900ea052a115d13d0c9e09c4895822b017201d4859807721ba055c7f3849100be1182134d325211108ae0ab8fe7227a09c489584910cee017c05c82c32052212411590dd04d221bc39a921d0d8a11e42b98153252e42ca115c1571fce017c248884921f202e40539285059e08ac88681752166120c4a048498062040443886808587055c0f180b9014e025c94e824f059e03ca138c0a701720d14252913884d344f40ab8fe700622424134827104ce193c0f580a7017243e416181e301aa1c747c28f89040619e412888490e6a24d4350873b08820c42424c67900ba40dc96a8315083213d615c889510910d1603c885e82df06dc0b742818aae46420a5c1170d0a055c7f3805d017206dc99e919d0ae60d7c8ab40e1914a0cea05cc4f502ae3f9c82a80590172447c0198281010e4a2c49e80e1029644f4146c64d0d45052e0a590dd02ae3f9c82a805909ea02e488f80330502021c40f873501c24b4487c82450519038614684f502ae3f9c82a80590172447c0198281010e20848e6918701c2052c86e86170cf24aec89e854d047e43340f58329027a091487c9355034240a2146c14b21ba0a341a286850cf244ac89e807d250d1c6e03e858b02d50d1627a81571fce415402c80b9223e00cc1408087103e1cd40a590dd04120a9496890f9014e47cc89c428d851a4432140d05502ae3f9c07d902901c203fc87c82810342012489c84f50172447c0198f8b1f0e18540e681d3084610fc1f18119068a04ec09c91410a9a0ca41a0865725764cec86644f582ae3f9c05c911f092644f489c80a70eae122c9b342b3812208140728155101902e6070814b21ba055c7f3905500b23e147c480b9205220ac2b5913d0e36433401882b10566021c24592dd113d0ace05381571fce03fc87c91390c2a1d6c27a42b18c9e00c433c80591042207c8e68735121207ac494903725aa0c541f782b10566244e45e888704f51c6e070856b017240a496e84e88adf45041a8856f040211bc063813c8173244c89e80e100a21c6c86291410c96052c86e867902ae3f9c82a80fb01220164053856b262211a4314862b0cde135486680b910fa082448e82a521f244e493cc75b0e6502e60ab8fe7005a20c48e680b903d6065493c49139056038684481571fce03849b94613865e0792070d0890fb244f496d90f902ae3f9c017814b21ba415402c80a701c203ec8149139088218543ad81d309ea447c299864d0926135406392210622235c1528735206d13d625892a081c31f6489e814b21ba19e40ab8fe7072a00bc0eb905500b2184c043881f0e6a40dc96a82b301c244ac9739138822719bc27a41118b164652070c02f00b2021c40f921d1042111c91684790a320384406810f022604441b989130af94b9e053815725ce3f9a309c1571fce184c05352e78d221fe497352db829643740ab8fe7005e415402c80a701fe4174441928b010e184e0b88491216644e489586910ff1052e309913d265a055c7f3936b02ae3f9c0a590f925b643340188613227a415402c80ff26f620848e68729228205dc844882b0ada447c964865b26aa40a296dc613045244f2941c3e30ef31de41934613814e1a4c309912b00fe42d489c5143809a11a289fc49f2285184e0ab8fe725b6447c3098031005a433481492dd227d184e89c84b12506191c327864b219a184c8a0528382ae3f9c248867720aa01640a590f901fe021c9459282a5b719dc0ab8fe70922052c87c905501fe016401991eb810e4a2c49e91db8e9e401a89fc2fb0e3712c489c46818c9e4d52274c66f00a611ba260c677092200c41c1c64f09f90dfe13283e28297052c117913c851b42cc0ab81751fcd052e053869320aa055c7f3814b051a122c24891eb22550a3605382c10d26055c7f38f8b1f0e243c81491390eb64d8c859807b0456468c886838306fe05dc146908906220a048ed414b8296088c866414b814e1a4c327814b225601fc95c928b127a130439d86a48983029c16080f7014d052e945893d02ae3f9c073c49124e9029e34080a72166055c7f392db02ae3f9c260902909d224f4945890f20aa24d489f80e7227a1c6c8669319029643e298cc64f0ce61d1499f93548d0344fc27480e7227a1c6c866864f0ce61a02487c02d00b24d4238dd13f01ce44f43a1890f251624f438d9138921f029c85981571fce243c96dc05d00be437489592db22714b8e2c5849f12f54b6e34c87f8921f13a40ab8fe7098240a401680e7227a44fc04380fb020244e482a90f90e86052c49a871a8297029c859913f01ce44f4339873510f2472c1af82bf25aa4372053c4e902ae3f9c2609029005a016c05390cd0296021c0ba81012701052e89c928b127a029c866871b0e76052a38dc4e9227e039c89e86730d42401c323864b223e450425886138ad213d60299310829720848c3861501ce44f429a814b09624ce20a5c4e902ae3f9c2609029005a052a053c1571fce13a42609029227e039c89e86730c9e44e427a912b014e1a020a5c5330a6a13542589221223d029e22381d500b600b449b8935127a473490e928b121211e4043814b014e203227ed261010d13d6073913d0c9e) (ReplayFast.packedGroup 6 0x6440c98a01140600a24edcdf709b63ca2377c3dd03220f4c0c9818f05a227cc4c48029140a27643778a009313063c5038a0313b61bbe0718e2709b6373a30ec3cb07ba0a7c8f585c9032206342dd8193089a476401489b30c3a4f342868a01131202c46fb461d87960f7414f819303221134014863109b247ac2e483d30b7611ac28693c90c3a377c8bd93af0dde373a9e4c1930322476474d917b03260644226802923b20f4c9d78e190ddf0aac4f9461d8326064422680290c6211ac26a818f13b2281431f863907a619540f48873239a251449b93c922f64ebc39989f30e76038c3778e330c3a1a7a9e4c63f0c720f741e98757259f1ccc6c6d17b05a113661e583dd053e47ac2e481910b76064c6ff8ed109b200a40ed86310c7218fc759826b27923cc49e58f4b259e11ac2868d8d10fa47343408f6f0eae1cba967c1db1bfe0f2c1ee829f0b9216ec9678a010a1a4f3625984b5049d4b3e0c692cf13654f2e8db84a30942093a9e4c3cb07ba0a7c0ed8eb31bfe09ac0c689b30b9216ec22a850f14024b3e05889889b1b064c0c7868500d6363226cc3cb07ba0a7c8f58ed11bfe1c740c9818f089a113c7988f4b00721a1403584d91d6609ac32d9219259e21ba26cced1089e3d2c0358685089a3cc401c8193031e13647b782411b8204042478087103e4b3e39a8d8da5a24b3a26cced1089e3d2c0358685089a3cc401c8d8d07ba060c0c683d3091a19349e491d111d24aec910924108f2175c26c85390bfe212c47e852301aa0aac16889b9016a27d29e4c06b0d0a064c0c7888320ba4b3e10492cf1c6d47ae2e481910b76064c0ee8029089a113c28793c91bfe3cc47a5803927963acc11382291b823dbc080849300be19dc8f553cb831a09ac9e353c98b761724226850f089e4f0c136865514064f246f78df3007e4f2c6fd874b0cee123499fd33f12114f2e2dd85c9089a143c1368a0327924f2c6fb53c9831a09b44da80b127914f2e3ab874d14214f26136898ca787113c226818d278609bc9e3ca03136a4f16058898ca78706440c68def1be637743298225044e08a46f48d931bf600cc249874b0cee1a8449b9187257615340bb813b1ba54f067008dff0c920f2c1ee829f1bc606441e981931bbe0b4c15689f304da37740ed91d9005237bc2278df300d612344b349f38322064c4fa89f300514efe1368ddca77b01140278d931ba605dc1128de8a77705440d848d58bd6102446a53b9816a067237fc6f30dfe19129dbc5d1016a06747f393a0a76b103c2f9938f23121e5c9cf53b38d7a1efc23d872d04261a6a9d8c7e90da6172a9d7c1df03ba0b429d6c5d5211d4eae0ae816100514ea610b824ea74f0d449c453a584c20b5a9d1c44d08a2141a9d0c5d125a54e7e37e86f10c894e762fc8d22a7371c0c28753998baa4e5a1dbc845125909fe335937f2622030e06181aa84f309fc1db8278a72f0fd4057819ca72b444c7ed848f22414be63a992f8a72717b43d0938ea72309b419e52298bb21e343f7922927194e3e20787f4a71b14e42ae4fbf8bba3efc98352e78be64b9a9c5c3e905be4e1a9c4c66d04010b663c1855c85ab0b641e882d4a70f096413d53858e06141a9c1c20f071d4e0633182009203095c480537b91e221a29b9c5e523114dbe44882b6a6d71e3419d5363880646229b0c50312f60e2a44cc2b91132148a8cec07b23394d4699c82b8a69b1f7c69e48b1908e22c41b8533990d6225a996c203049923d633686690aa1229619d88a5115622f447a85b10ab94c9612c82e304f54c1e37485dd0fdd4b9e2079188a5bb0ef419d52db8d7e0952969c4c709c54a863d187f4a53b16a42ae5287843649a28d7c7010dea1912886c40d221946560f78352a3230c6c1ab51778f4244f28abc4550a1145063339310842b08541c4513d881a44e62f287f4a257131c26e511f9166219a886c5e5217d43e6430890aa1bb07bc1aa50cd898e148a862c12306ad42fe3829188a1671a5493d508f8252066a844d177067541561e8829aa05316ac271427d865a09f20cfc3ef0bae02d4097819e9203080c1694899913224027f3c8f110b93f1626985ca9f7f25d447884e29f7b210c4274f8b84be1c427c4c0511d593e1e10782d09f0b01f48dc456f8166036417081b5095f041c241c84110d109c6138848300d601a47de448384e23f140338fbe84e3016c02e805f211d055e32d9354817312bc85f40a7814e055c05c91390eae4d9a134c6850411055e05c84bd2271052e9aa810110e102e605c80a702ae3f9c0a5805700b6017402f90b321ba44ac34982cf0902120c8ca414b829609c4895422b82320c9a0a5c1571fce052c0158033005e00b488f9089205208ac89e867702ae3f9c248814b005600cc88f802f211200b4814856f08f224d439a82688457055c7f3913d092219dc115456f82ae3f9c89e84910cee23a449e822b84564334337913d239215ba0a5c1571fce44f42488677045643340a5881f0e6a4874134847889db01dc9424461836e01d48d742698ae608ac86680b902ae3f9c23084ed216609a4112910d02ee4c1c844426981724374362835f02d2477413444ed82ae3f9c0ba8153221a1b1411290dc88c302e403b807521ba42cc161c1530d89052e05c81571fce021c0a590f9020240a489c804b0586006403a90b325a6))) (q (ReplayFast.packedGroup 6 0x1744cdce2b13363b12502c75707961f4c13783dd053e28142478c351e72014473687d902ee3c7261ac7570b760f2c2a88c2f8e9a1fb46254a05879609bc1ee829f07a61f642218a051e093096080826f07960f7414f85c90b76143457a4bfb9c5e0d147a14a058e9a10d4612483181be09bc26c83cb07ba0a7c0c88193106228148ec804f03ea08fc3e98a06944f06340948b54940f16ec2e4850f079606342e285510ae2281c6058b55186a30bc3c6812f1cd9281e26d89db1e023ce472b8757066630443708c12940b020c4f9c7d9049526e62ab8c2e9063037c1148831136b064c0c7899b859e03e2418c99b01be040413784d90056386404d80910eae26d441088310176136c75184b325dd26d602c802b1372021a4cdc22904663a7a4c4c4db231d251e4a391d12441252e2ab83351819226e44d8053008e368a44dcdb1008a3a8a3b7c4db15e9037e1ee83d301be19ee8bd82d68c3b0dec94042f58322063c0bb81711d3e39cc1bd816481bf13641e583dd053e187475980df0e820bd433d876f1b4604044a5889b1d35252e30e82f50ede19ec6d1810107960f7414f84d901be1d04759802b0326063c4c491a3136a08cc74f89f3104648cc4cd894a93e7040401585c90b7e16ec2e289b9010e017c02d90b9264239ca4dcc17702ea391c739805126423a8c2478ea4936b00ac3a08da30202262412a8eb106f639cc02d89b5010e124c0b88ea300a2391a4dac6730c921d042e485bf0b761714411928b246624f44cd86a11c32122c248835d2171262633886990d1a3a94758805f0c92124427e4933a186021a3b7c67b05ea0f2c1ee829f09b2187406f87411d66064c0c781e910e648cc4cd876f01de365a3b7c67b0c3a040475983cb07ba0a7c57d467b85ea0f2c1ee829f09b2187406f8eb30b7616fc2e485c5126600ac6ee8d930caa486443787350cf6377c02e92a68cf71b1c3a08ddd0caa00ac90c91cd126e21bc0ea8013002a0f2c1ec89891bf61a341198de9136a37bc222867b10121dbc322865f0d7238141aa8331182119ee33d867d1c1247c46f949b59bd237741e583d900a2374c1a9832f1829262633986a1092612446f78df300a24b8c6e981711bb10bd61e583dd053e136430e80df1d6626246ee86550e8200ac0c6818f243221cc9198a351b9e0abc98e82f4931316ec2e484d9008e143c1e583dd053e187406f87411d66064c0c7898903d221cc4a29233123e266c0778e2693370abc07e82f69313011c0c9818f1d46136c5fd82af129703bc70c40df9d663ad432a8e0103d221cc43b883323a2037c02380511b8a39a47b18191031a063c0bb81711e2e3a4c30a8165074e073a392c0f923ad037e700802b0b9206342dd818f0a1e3cd426d8bfb16aa2ecc910846301be3714021812b1cd1037e2e485bf0b761714080848f092602ec7a78f631ee6037c99391d68c3b13641e583dd053e17240c885bb03264764022850f0c3a3cd47008dc509b609bc0808af48c3b16ec2e481930322476428784d907960f7414f8741009e01140c9819123b200ac0fa861d04de1c946d88e570202252c760889b855a19fc02e82f7113608224a5c1930322476411281771e011c96137818d09b6194c48f8bfb16aa302c4a382ad23a24884231812f1c96366c11484931cc518763a086c7009e01146c98dd30c3a4ef46ef461d8326063c156867f00ba082443f894b0e4a03e46e7851b1be605c46fb88851bb113661e583dd053e17240c883d30b76064c26c861d03b6078c8ec899b0052143c2278989136a09bc9e18e011bde37cc6ef93c105a61d041568dfb146609043608d93091e28924dac44f0b76172428783dd031a0f4c6ff8f7f1e623d2c4da82d31da20ab451380b5137126d633e8039044e08a46e08f6f0202123c02f80870e8a430c803498987960f7414f861d032606440ed80290b7617248ec850f031a281c4da8e3707960f7414f85bb0b92064c0c8861d23b2143c0ed80291336078c26c83d327860b4c4c4461d89b20f2c1ee829f03220f4c0c98a050c3a3acc4f982d303ba286c0144e37a78a37fa4f9ceb30326063c4f989891efe0abc0778e36931327cc0c9818f01f206440c991eb03ba00a422689889d673acc9df8dfe8c3b281426c83cb07ba0a7c2e4819107a616ec0c9850f089a00a40ee82d3146a47ac4f98eb30c3a37fa759c26b04de3aca8f5d1eb055e0aac76a51eb8b9216fc2dd85c51c360ab48eb4a358326063c07c4a0589b20f2c1ee829f0b9206441e985bb0326063c7798de31dee3a7451a82730a1e113401481dd05a63ae44f982b501f2387a26cc3cb07ba0a7c2e481910b76064c0c784d91de6378c4cd8e9d04e628d4287844d0052077431c89d91d724f2c0f48ee710de1a14035873504120a9407c8a0501c6387a51ace9d04e606440c98a0709b63bac771844d0052077431893cd08d5266e6f18ef307960f7414f85c9032206342dd819303b64764014850f1dc6136c50189c7015e266a30ecddf1b9e3774155826d13e5136626c83cb07ba0a7c8f5819103261874136826f1bba076c014826f032606441368ddd23b216ec2e4850f1bbe0f741e9917b05a2373c51a82ab0dd2289a51acddf07ba0f2c1e985bb05a2373c155918914691bbe91a80868c3b0f2c1ee829f23d6136430e85bb0b92143c8bd86ee940f) (q (ReplayFast.packedGroup 6 0x37cc27b8f8917f5367e6cb869d1855365e2e485bf0b76171485c8d971e9d366e03080bb1b2637146d18d978e8a19cc3278681239a189649b869e80c324cc24580bb0322064c8ec8e371b2637146d887450ce612346da835d1b2e064c0c881db089e00a40278d9b012247646d880390c9a11144aa8885237246dc6e58d9f0ae61a64030810f1b4a1a7c1b786249c6f064c0c891d903b6124c2488f25089e00a40278e57110a05c4740435d87ba0f4c0c9818f01f246d41ae4dffa5e625647134dc180b2016c3fc8e149267281c4994da98d221cba6bcc8311e492b363338acc985746941274c258ad2119a499cdf701762d546128c2b0e9e24ca615cb551856309261ace5702e2236c7404c2581762d545d98d79186a026c340931910ee4a2c6128f629af3017c424809a989745ec70c4c358d3a17242df85bb0b8a42e4424931900ba016402d8f4f1d8a38ac742928506f60952617cf2509823a8a499cbb30322064c8ec8f29005a3d0c33b805f126530ae2278c2b02e2236c7444c2b8322064c0ed8029009e397a612c02d121e021c02e805b11b639d44da8e1497f7374c0b888db1bb124ce4999006976704046fb44c180be13025aaca071b712d4e035896695eb024407e88398a3620e2566c4f725f1297652e86930d1e3b6a52ecf910d2e3b52513c05f08f127fe36692369373110c0e549899dc63bac4a5c6670edd236e0c8818f0b16059a44dc64d0c9e3b8c0298e9c905f199c258876f89ee11aa364c36714b913663e987f4899b1e843fa44638322064c98640bb940e3baa052c6cd1d5101560c8818f02cd001e1e583dd053e13640038ef31bc60154771805300a2393c023802b08c63bac7778e9d03d221dc945827303aa36a40c684b1099a02ec773844700be12440438b53024a029440740bb8ff202ea266cda90322063c0b893a902ca39e2231c0531bc601441e583dd053e3a7477982731c9e0f2c2dd83d90fa6154477d835b066a1fb460940bb82e239e202ac0071bc63bcc26c865309b601541398e9d008a36a401580bb2442235c39a804f1c9e01146d48191031e05c40bb8e791dbe4a040b3822506be162c75c86c51dcd02ee2458493091e118c77740558b76172422a850f000e378c77984db09b20f2c1ee829f00aa01140278da91c9e02ec0f6c1771dbd02ee05d8e4f0692289c60540bb9c9e11542dd85c51df615c44dc40558b76172422a850f000e378c77984db0ca6136401583cb07ba0a7c74e80bb00aa13340f6834b0aa24cdc77d44cd9b523a7426d865303d221dc12a91d12442122c2478463a38a3b9a0f6c4db0ca6063409e854d08c6238440981e881773a740c68b550056010c7278129031a07b443b91d10176118a250caf316a602c46154007800e037e5038f5e817704ac5aa40b7812203f405d400787960f7414f84d901be001c3b78db9000e0f2c1ee829f09b2037c3b78d79094209bc01585c9030606342dd818f016e1154222865309b6143c4ff8b55176618548bd8c331b2e17f42ea860d012203f44c489210176122c417883310be236c6da84631296002c29e88a30d92145426640b787960f7414f84d901be001c3b784a104de00ac44d8db103aa01440f484b110be36d4223894b22f6365c04880fd016d252e0c9806500d2365c98f8d9e816f02dc6cd476f89421dbc4a58a07831a063c44e494b808e3ca23b7c5bb0b92011c2878043008a09bc26d876f1cbe136c2dd85c90a1e0f2c1ec84bf10be30ac72d848d1cc61f4c1ad8249140d227630a81cc8edf06345aa8043008a0f2c1ec818f0252302c9228352894300ac6c98047008a010c6f78eb31bba12846fd87d31ba637746f783cb0b760f642e28e0506b615c44a544a18ca61d2c48491cd126e37dc25f885f1be6123433b86a0800f037c00384a11be61a4485a80071bed128600380df09b200ac1e583dd053e16ec8bd8dcf01fe13f46fd84a1091e37bc6fb80530eae3acc3e98551185e3812250c02b01fe13f46fd805f010e208440f91cd0e6a12841148ddf0d0a4b42250cddd0caa3acc90c8ddc800f037c26c802b07960f7414f8101000e12843b7889d09fa28168bd8e3289fb017c3a58649092219dc27e489d80be111c080826f0056024444e8a051e5a014c0288eb11cc607540f480b790de21cc0058833024a02da502c101091e262244ec74b0c92124433b9261121d1dbe0158831020209bc7a3874b140a21f444e82f7054a1dbc0288e5b146a38ac82e8ec502e205dc34991a31d0a0dec782476f8b9216ec287876f1e49281632485c9032216fc2dd85c50326461c8e681e92172476479289db89b6124c91048318d2242d2250c007020209bc26c83cb07ba0a7c2e485bb0a1a30944ed8f5b00a61d2c04d81d50d0221bc439923305ee0a9451a8e2f00b22b32003c26f01be136401583cb07ba0a7c2e4818d0b760f6441881e303aa19549aa886f0fa628142868007088e017c0a5848f1e523d9c028835b1cbe0cd45a78c0b0156049400540078b9216ec286865526aa21bc0ea810104de00ac1e583dd053e001c24584a1159b00ac0c68af5159a262c4ed80ab00a2002c0928e5e894301645fd40078caa4d5443b928b10e620cc080826f0296243c00380bb13b638bc7a184a106892816418865526aa21dc94580df09b200ac0c9818f238e28140a5890f00be) (ReplayFast.packedGroup 6 0x2d3c0b88e6281cb003402b807f00fa01e4048ce2f1d1237dc7648991005a024415580e49323021c48789909df713dc17d4ef3964e3ae2408c81126953b7e27f924c8ebf1d7c32e87149db70f2c2dd87170e2a19943fa4ed18322064c31e863f00513ace347873281cb039440f4e75807e4dd44708813243113e602684f9249939b61ee83cb031a064c06580cf00960a6a71ec1910326077403f80289c6f010406548718cb600fc43892189bbb17240c685bb0326033c064804d0a0d188602e808681cb075c9a3873504120814072862102aa002a6e5c6490d41371603b8dbd85a603d26daceeb1ec64a9c7644db19dde12447734d93886e222c4674be59c5e37dc07d8db8976706440c692c095db06340c781ca95cb1f5c3fa4a35831a063c0e64a29855a4d0c95340a5803600741ec85c50d0e02924c7d24504011dbe0c780f48d031a046de40bb8ede02ec4c78d93140e2eca4c8c191031a00bc49990cb1ba5263e3b780bb031a063c080889d1b711dbe05d800700da281c71780fd1bed184e5dc80dd17c912d64978b00800f06340c781cd0c2a001a231c51b145101563338047096a1dba003c00700aa0f2c0c683d3031e08c44dc435d825a48a207cc5c90b7e16ec2e28df304d642e2055cb2b15aa02d4579406187ba0f4c51a40559bee02ec02a80fd22f638ba02ad17b1d9237dc00380bb07ba06441e583d303260b4471782ab1322263c01480450532026c1358aec800f02ec1ee83d30326063c02a80ab1b723d0c5d980071ec601841698ec901f20ab4717851b1605018602a8db901563d0c02f8db101762ecc6fb80611eb606440c981dd1b6a026c1198f0906ba118c014844d1e52123c572446380be118c028848f1e51118e13580870296208432d91cd1e52184c2314db580aa01841148f5a9b5b397c0b88e88800f001c366806100aa3d6c3a886870e660f741e98d8d000e018402a8f5b07ba0f2c6d68229053136b63a886cd0cba4ccc3898dad243536c60c881931266476457f47258b920f742df83d30b7617140c9818f05a61c926d6c44d079616ec08792369b4b45ec8eb4c2b84523b12612cf0502ee396a57cceb5047e3c5a0e7c18d031e073a33dc087246a4a9a231c0511cbd0d7672f81771e1102ae96580aa821f1e5c3fa40ab80aa01847ad405580c202ec02a8af91bf63dcc6de802d020202ac0878c251d9a0174953887d11064734945808709160d74719867b08c601440278f2d02ae3ac2612c44f0322064c0ee8699005201440278f2d1d62055c43b928b140a19ee95c890e821f02ac57c81910326129408791d91855043e05d806115f236f40558055094a0d746fd8e331ee6398c796810f234a3b32087c4450122016401681d7254e21f44068885021e3a32055c06115f201541ee83d31e8e19ec0554b4f8322063402790ca824b187474640ab80c22be46de80551ee637ec05d8193031e36940ee80ab1e5a123c5a740ab817637ec00383dd03220f2c0c9844d0cce476427b80290532014409280aa969f2bd407c8e32824b12c461240ab9cc63ac413581d500be111c01683cb031a0f647bb835b0cb20cd49aa8c0b169e049443780ab0015369602a806115f23dcc33e8dbd00be02ec6fd8101005a06440c98ecd055a0824441928b010e123c79691d9049d2c9e6ef8ed51d8a2bd470d4a3585a628d257fc02d006637ba57cc0070d861d749b342e795fe0b9c57882e3164d0b9e16f82e715f12bfe5768b0705da2bfa6d1cf531f1a256471e4d9b9bd23c147808e9f00be2b9632d814a828f0e941ab405580aa051c00386cd0ea61974389898b879616ec26c4933806200b46ee4147800e01545668061017637ec6de8f2d005a04040a38eb102ae196c43b928b1266052c487805d1c6626d476649338916123c42f8f46828f36f43668147126619c4348869321ae3b34043881f22f60bca499c6cd0ea61cba364c04f274d0bce39a891d1c650156003806101760f741e582990d9224cc6fd82670d9a051c080802d10623d1c02f82f30ce2118c0278e6302e2021c746881f00aa48742b98a2685e720c47a38ae500be040401680871316208c152923305e52b960c6818f085a18540e7498b8ea649ba499c00707960f7414c82290ea61b3434383dd07a64b3a364c0bb00c2001c36683cb07ba0a640a38dbd0d0e076c36683d307b2171425e87cd0fb208a46e58dad07163aa43648da4828f064c0c891d903b60f2c1e983d90b8a122c42f89331b7a1a1c114823f0f9a3aa46d28dad0716110c0a38dca9267076c1e583d307b21714499848f1e8e1a1c114823f0f9a3aa47628f050716110c0a38f569267076c1e583d307b217147968687045208fc3e68ea91d823c041c584431e7a051e1b3843514b5018600383dd03220f2c0c9893300c2051c4c591d905322b324c5c48b10be1a0424984911af11a066da848d1b61051e6dc83cb07ba064c0c889331b3e476414c8061091602ec0c78491176637dc947809b1e8607541358681068a3f0c4378e2f0b16262c572809100b2051c7444061926606440c980611b3647646cfcdb909263ca26cdc061126602ec6dc81910326124c2488bb31e5237dc7b1809b1e8611343a2826b0d0221cc91982f7055a3b240ee92e300523a240288bfb82e2397a030c933091602ec00380611b36124c2488d9f1bde))))) (q (q (q (ReplayFast.packedGroup 6 0x193449b893d230e4a2c95d80870a9a015c02d8e8502ca0dec7828177258e396a1c1c0df0322064c792844d009a00a428c805707051dbe05180df030606340c9805f0cee48b40438821103e4a2c8c391cd243a24f423c87751b1e20dc3e58f350ede1414484826701a11f2e2ff864d0f96488241bcd8f0bfe028c0c1804d00963cd475a864d26ea1f2e26388be8eeb037c3a292f30e4a01340258c2e8e4b03e4926400383ba037c0c8818d032600ac001803300621dbc3a2851910721c9403b8029089a30bc14a80d109fe3ca228cc5c9031a16fc2dd85c5032642e428c8f248edf06340c98f350a323ad2392c18d0326389c28c8e188563039404080df031a064c1588f390cf700ac33d42b180ee45ea072c3dd07a60b4c072805d05623b9c77b894f0ede387a33dc03300623b8c74e85198a0a130614a80d085ef00348bd42b181ca017404080a303060bdc6c784c1001a00ac02580871d6a0ac439244c181be3b7c7b182f780ba037c0c681930e8a4a9c4b38a2911061934133928b010e00ac06880f989fe141479440e58102037c0c681931d723b1476a874509823a6c14a804b01a213fc764408181be001c05d800d00ae0394040807701f20bdc28c8eb91bbe00b40438ec9251624f44178f308a33001c040807701f2037c07282f70a3201d433d802d1bc637cc6ec88371c022d4c0ba864b1bd21f2c702467b8cf2001c02b800d0176037c043881f25161cd449e90370cf60ab4773922d1dd61c7c41790071dc519ee00380751e9e3a4c48c81751f221f4478b4519800e015c05d8eef1bf63b347b9802d0cf50bde003800d159a0bdc6cb8f4685ef124428c40f9940e03e406f86cd000e020403a807701ca0bdc3ba891d1e8e3b3474689191d663dea48ec0e505ee001c02b800d01762474441928b010e2bfc016802f1766374a48ec0e5010203e417b877501be1b34003807500ee3acc48e8ec51d0a4a547ab491d800e020403a80771d923a2448c8f6a8eeb001c03b82a51e86001c02b80bb0eea37ec766802d0d0a4d6a3bac00700ae02ec6fb8ec9005a1bbc81b42f79eb612447a140f981be1b34003808100ea01dc0728057001a02ec3a9891d125e3d0c07c82a51e96001c02b80e5010201dc03a873b1e8618b417b8dfb1bbe20dc33b90370eea1cd470289350c961a8217bc73b000e020403b80e500ae02ec04185c9031a16ec0168087103e208c39a9233049e24cc28484c316562b5405a82f71dde40dc75c493381762cc4003808100ee003404180df031a063c129893309d21c1c4c749338b3228d2497c007010201dc00d801d0106037c3228669049d247606f87530e761a3c7a180df106e00b448e8d971d9a3a3448c8f7a923b1244043928b127a1a9241bcdfb1bb2377c70484911231145639a921d22961b1207cc635106e037a040c0e501f202047a38e2b1dce37cc06f8519121e207c39a905d1d8a001c00685150d9a1a4c4998f42923724bc1088b008a3314647a145159be638ac06f8f4f1e86145428cc48b09263bec792451581be243c945893d25e620bc792408181be03940038057001a02ec48e84910cee020403d8515005a021c916881f2516487449e891b1c3e14647178e39105e37fa28cc07b1c2a1c7428c491b800e01ec06f851b0a323a2474986cd0d2624ca28cc0570036245c28c897f0406297406f8f291ec63dac366891b11423d9a4bfc20314ba003406f882f1e6a1b3449945198c9a49d228ac6770922037c0c18d7d1b9e25fc410881f230e487492084790a2a14646fb882f15fe4da46f7497f9bb226440ba8de88103001c00680df01022bfc016882f1bed02060418007010219dc24880570176063c043881f0e6a487423c8573164e25fc70d4b27892219dc00380570176021c40f921d08f215cc39a83d307ba0b440418081031e2c9c75c897f92fe1b12593c49101be41745938ec90ea603da57ac64d244124760038057001a02ec06f8eef1bf638cc0168d97010e207c39a8af51d1a01ec766868512392bd67778e331bf6001c0728083028a2bd40404db1854a1ce257ac0df001a365c57a8f730d261b347ad89338ea62126108873281f3039400380570176037c1ee83d312662b340438821239a03e4424821105a103e67a38ee701f224247524849800e020c12782190176015c49980df01ca2b34043881f243a36c47a98f3d09823ce442487451c013d4e04180df0d9a1ccc39d8753098212226d8c0070106093c10c807b0176015c49980df01ca2b34043881f243a20848e6801b1dde3ac46fd8e331d1a055c0a58af5122e3cb432c8f731ef6473c7bb4acda476001c0068db1159a3d2e2488d979e963d6a566cf471be6124c7a18f25159a365a7a5c491091e20bc7964f3d9c32256475a4f399b623b9c70f8eef1dee19cc5a7c51b24590396003808300fe039412742b58cfe4a9c10482b51c3d03961e9800700f20f7403f82d100fa015c00680bb0106037c12980e517f612745a78ef71dc63ae470f8eef1bc6124c9af4b4f969e3ce471c8e331c3643247134f399322207c9458735127a3cc449493711ee53cc67668ed525e63b0224ec49d1df52fee36686910ea61cca5a7c0df09163bec79884931d022d3c0b88e5681cb020c003807f04a601f400680bb1dd60394245808301be3cc46cf8e89228215ac5fd4f319d1a) (ReplayFast.packedGroup 6 0x19ec02f80bb010e207c39a808100c207b4052812500be021c40f921d04523cf441091cd08e208cc6cd87290fa6368a092c4711de647ac13440a5800e0f741e9818f1b8902067758003097a037c001806103da3b8c01980811dce049402f83dd07a6063c17984d509fe001c05d80871042207c8c3921d014a4dd477b8e9d12b208a46de8e1e85e7037c001875d0d1907b6259894a824b122c247898881030494245808100fa39e403080030d1606440c681711c9e04ec2c9927a824b020403c8e1f089e018471e8eb900ba000c06f80a51dee4d7c1bd8de28103018400180df000e3b4432e8eeb0eba13fc4c5871080c30034003804900c2393c0018081046607b2040c00301060202030c00d000e0124015800301be049403082f309f21c941198c250c9e05dc0068007009200ac73482f51c1a19f45a7464f9e2e388c33e864e8e4b00340c180068d1b185429b42f38006018434692ed01bd0186179812501be000c33d800d000e01347608ec5091e00ac76a80610cfa386c327c0ff169d0bce09280df000613e4179864f0cf71d444c0464f840600ac00680611c5e187602e820301fe021c40f87351b690bce0068007097a0bca27cc00d000e0134245848185e60bde794848f1e850bce3ae84ff0a6104960928002856304b40958ace824b00349654081801a001c02589f28007020c06f80810006122c23b81250922124c6cf8f250ce600340248c34824b000c04080df091611dc7968f5b1dbe123c7a3800d0092398c0b888db1d19000e04080031dde0ac47968033024a3b3427c8f470902003430e868500ba021c17b82f3103d12060018481010113e6001808109f2003424044f9889e000c0408191032613e4758851783b6012c01444f9810204940018ecd1dde01741588f2d006618740438821239a461c32d8481257607ac024812d1cc5049600180811dde063c27c844f1c7a01fc0248e630c3a05dc28b8f0d00b6049230ec0ff1409145e00180811dde0ac479684f9089e38f40258eb10cb600cc0c6808710e2208413391872442135406744f99e8e0ac4796818f090200340248e6309f203fc9248e3289f3017c019808702ee2084786918705021f5c7bb448181be3b7c7ad42b181be0134072c5052499000e040808301be06340c98003089e0ac40158033006200bc71e80f901ca0344392829509110ac6001808101be0ac428b84810cf6145c22784711c7a01346bc8f288903020400182b1089e120471e804d0092012c7718f350e8a13e2240c08100060ac428b80df0322064c30e91d90e4a026c7b18eeb1d92193c240461d9d8245ec02e8ee31c4e03fc30e80868e4b199c955461d9dc647ac30e451781be03e4006924c8563000c04080df0562145c006805700f23b7c77587751d91145e158800301be145c33dc67b1d920174392876f22f61dd671780ff0dde24a23b7c0df0cf70f741e9867a8e4b037c1ee83d31dd619ee6c68bfa8a2f0ac432684550102020c28b8eeb0ce6012c12746739dbe037a28bd17b23d6145c02c861d01fe021a30ec81f25161cd449e90371e61145e70d8517090301744b342b18006113c0408e3d00960ac430e807f01060f740c683d3031e45ec16b848104aa0e9c0e5461d80fe26d44188eeb0a3303fc71742f59c9e03fc70642b18102000c2278e3d0096012403f864d01be0bd41588e4f1c8e397c97984ff1cd21b344da87531c1a016443882671db50ac600180810c9a14644109187239a4aec03f844f1c7a012c32682b08a33113c71e80490096193417a869900fe064c043817100b214644da851725e64c7c73c451980b2370471745178b9216fc2dd85c51b490bd60068937127a461c8e6928b2576021c02d82b111b6390a158c2b105e913e60c78ea31cae193c79a86730d4224dc8e6921302e23c0430e8e80856304b40f54183831e4922072cea31cae19a414a8201068e094a001c081000603940c1802b00661c9406f41838106037c0c681930306032c76f80c909f2099c14a88e10562122227cc4d50a2d0e0e14a80c88307037c006804903060e0c26a84f9230e145e57a80f88307012c024804d001a028c2e485bf0b76171413384f9230e473448490b91d46060c07f8c4a89f313e40c8818f1042239404380ff0a2e19dc23c857322f6059c70681711c29145e8bd8e2a89f3064c0c7805f00ba01644cd4383831a033a0c1c64d088a060c02f8677010e48b440f921d08f21f2c3f087e31b0a075440440e59dce017c06f818d032619ec06f80e506f50ac6409890881cb19dc6c580a303060634026804b11363b8c74e80e5019e099c484886f10ee48748e8924108f2488426385ff26d1039606f84ff1dd5000e04080df000603947738ef700be0dec01582b086f73b7c77542b18cee362c05180df03060634026804b1dc63a7477584ff019e099c484886f10ee48748e8924108f2145c289936881cb037c2e485bf0b76171407f80e50562475c7b182f71dbd0ac633b80df031a1d1415880f9249a033c015804d0096099c751864f267d0ac633b805f0146060c0c7803325e6193449b8935230e4874910924108f2135428b8513249a4da400692491afd039606f818d1e9e3d0c27f8edf09f2033c015804b1e4a099c75292f323aa2422001c081032206340c780e503ba0ac4001876f1e9e19cc3a2838325e6)) (q (ReplayFast.packedGroup 6 0x14a44aa49818146040a4bfc1ef04a925ee3b38765060214a462489559a9a355c05986e9098e3efa4a7c405060207f412d829a9297101c5d64933860a1d9a497cabb156e0b741728767191224a6395872d0c8915be20e856e89831084260491d8cf2372a48dc3f5276d245e2e7855c9213196c9a948e5891a48420a3c7a9028d09fe335827e8a330c0428c48db8bf2456a072c64b01c90d761f9835c917f18049dd489b8bde4e6a424c3f1211d20e620290dc906f01d499e482d80ba4df2414c03f23051f8e03192d08fc30624416411583120452365c7e30d951dce3f087729043062441448078316201a04ac18b01290df60c5837c8633076418c481387ea1a32259c409096512261fc848884d301ac1344281807a0a02404c3f7260d1f2e028913e8eeb113c4aa476f80d2245a161c669058507b633581ec8e67100c9b947258be64e3a377c07f12f5161602985848d1b177c9dc467d85f611dc14c4147863604dc0a3467b8bb204ac1fc819a8ce7083c934464f8f7a1f0437f461d87d20bac21b427f88ce17c413f45c58bb64e5a17bc5df05ed16fe28c86450fce0c7c596451984261cb48ba4517a40a06ca241c1b509060422280c60102a206ca27cc2ef12d113061839167088512e62128f86896b131c2eb85b289671e8c3f944a787ae0f1c0f7829a891317840ce448187a20f141858707053d0e0e083883b107a4544477902903690dee03b925486ef1c3c3fb43758c16074217bc0b103390bd62ba884a85e70f04209843705cf0d8415b42c380960a5410042b589de14042e542b386ee0ef41ba41b18c0646b40d8423380ba40da0f6c051243d060e03791dc829706440c98516824b1b346d440e58cea1a8a052c23706ad02069528208806b13dc3884003800600d403984ad024900d60018081024a281c7a18a0700da00d471740618d1e1ce201ac08100c2281c77583d300e20f7403682d100de015c07280df031a064c0c78035096a02ec23b80c90196052c794826709aa029201ac44701be12347948ec91d12199c913847703ae41742b58df710fa00d472f4061940e01847ad412589e2001a040c061000612e425f80e501023d6a072c00d0082001a040c0e501be06340c9838301010396040848b031a064c06584d50192099c79480a58c9a39d404d409180d6253a040c089000d000e0018b5480c3000c5aa83d3079606340c782491371000e06f83dd03220f4c0c9800300c20204048848b014a060c0ee867b01ca07b43ae82f7089a11dc01480bb00ee0b5c09282af1c5d07b606f8061012202940018183010219741e583d30452262c119844303da084415980bb24760b9a159c48b08ee12020f6c48b000e3b44388847709fe0bda0c1c0df000619ec06f8061012202940f6808101ca0ab40c141ed9d8a123c760882f1d91060e06f80610122029407283dd07a60b4c2458a0705ee11dc05d8125831e03d45818e2f01f3146c7a140e59e9e123c79a882f1ec5029604080610006037c1ee83d3089e38f40528007017601e416882c323d62c2a052c0a500f2060a052c0df089e018471e800307ba0f4c16882c30122122c0019377089e018471e808123d60f4c1ee82d10122122c1ec80a51d9225541c98e891ed60dbc63240a581be018476f40918102018406f800307ba06441e9819301221d7407c80a5089e38f4253932705a22fec8f58a2118da00a402b807d1dbe0f4c1ee82d123d6287c51180bb010e208440f8735268e1d1c2e485bf0b7617147008ed523ae0acc74940a581be000c030809101f21d7405280810ce6001c05d8057010e207c39a80e500ee3b1495389811e9d03962df80a50b7617242e280df0006018404881ed1e4a19cc6f9808101f202ec0038057010e20848e681572172207c39a81251e9e0ad46154091814a3d0c04882f30306113c0308e3d01ca017402c8e1a81cb0f4c22780611c7a0f74168808105e63b44048800301be4c5c34592eb01c90bce048800301be4c5c22780611c7a02041ee83d300ae01e416880e505871a2c98240e58a323ca46da80330ddd0246052808100c2001c05d8057003a3d0c71e807d00f23a2404881751e11029600180a5005a00bc0728aff1056374a072c0df00c2029401880330586039475142c381be01840a5c18d03260e0a07cc031006606340c981ed15fe3a8c27f84c0814b018406f80a51dbe03e4052805f0102052c1618519010e207c90e8e2f12b23d8a161c18f00ee49220a5c3dd07a6063c16980f51c5e187476440f9814a020406f80030cba1b343a8814b0e221c4c27f8267052a0bcc06f850509fe1a1c3a886cd0e660a9407c82cf0a320b0a07cc0df09fe135402f8ec901f209a48b4937485e7020c244414b81be0294030814a8587017c4388f28829706340c980cb0e1e0322052c0df000619ec05241258d0e1b343a883dd07a6485434387510d9a212400340a5814a017c05d8087103e1cd4003808100060b0c092807b05e6185c33e8e011d26052c0ba8af885e748b417984bd1ec50bce28d84bd1c5d0b0e02f80bb010e207c39a800700ee0b0c95384bd1d910b0e02f80bb010e207c90e800700ee0bcc23c80750e6a3b541618e9285e719f43428ed4814b017c05d8087103e1cd400380810006037c33d80a505e601dc6da42f38176001c0c78125123638ba052c0df0006) (q (ReplayFast.packedGroup 6 0x1f9c7154793a47a1e4a727c31d06a9266e1cd899a9c8f037c71ec0851a7138e638284b29c6721640cb4e2b8636117c21287e912e537166e282749c4f07bc185829c9c471e8c3924d4b814602cc0d585f11a95366e3d38d9a9c3f0c2c0f787070539386e4bd80db095d0e0e2eb838297671c1497345ada2a203645d985ad0369386613d86d90dca1fdc6a64e1583ea0d4a706c29904ae0ada704c7030fed38161f582f69c03083c1c54dff92f6355a6fdc6bf0ecd37ce0f08c2a9bdf0f3c1a94de98fd2097c1f141fd880a07f43d383549767061c8a88891176622f26f1c6e304b209da5aac0c716a922360838819903222326efcbff13722d7a6d1cda318313776239851e9bb31afc18581ef0499374e18988bc9b9f10740da4b2d83220c745964c4b81da312a061c1350185372e126807104a937160f183529b830374170915c8da3036420e86d09b7b02bc4dc8db5a7163696445885c9b4726e45bf4d9f83f6493a6cdc1f706b1365e09881350051363e42e80b111e24b4a232c4650a153636203925a9b17177437488de9b0b012497a4d7f814612226bec1ef06b135e61eb83c907ba2d3a636c3d707920d52625c0eb005130d618f8780902320441404c2f8bba17845cb4c2b863a00a2612c7a70fb52fee473841d26a12ece15b836b035d2d562f881aa96a7206446845c98b7617246ee850c969f45b492983e2964f0b941758bfe94bb105452e4b038d821d9a57fc6c10ed92be60f7824e95ab1af43b54a5d8826318a510c31f07c525165d082f71a8521ce4a2887293e70f8c8b6825f0c8926d68a98436931f01342374981803e05aa3bdc77b0c8925ee06d8603036917a62f48a2092ef04dc0d5492f81ba042246fc0b325a5221e37484308da318040da45f58816031c14f44a781b2053c0d741a9919210da06fccc701be16ec2dc8d731a4e0fb455d8ab724021af41d881a90db2129c62482eb11be1f6c2ce85971ac235a44978981073633dc18d864f0f7a263c6a685f5191202cc203825904f60d54443866922a2252c28086d117e6255621383e2925f1af43ed8abb156e10542098c89136a33da46fcd730b7216ec2538c490db21af41f687830f4e26244aa897512ee222c8a689b9175a17c46a6871901661b349c5876b060a3222253c6d90d7a0fb455d8ab70dea1c0452e84a70fb6165c3d9894b1ad233dc46f839b19120b9449744a78db21af41f68abb156e1e6c4c491af12f2234c2538437073633dc18581ef042e0932253c2dd05ca32240f789f2835335cc06f92011a4e0ec40e985f1080e35342538c490dd202cc4bd81a9073633dc18d81a506ad06a60d4901a92f71af41f687830f4e1e6c4c4897b12ea3224445938a894f101c0d2830b03de129c1a94acd90da12d252ec4150826322422f8cf6946b056430081b2944717042834a2183a6101409b80c7035527ce109824c937317849cb49738c8a252c10e838a903b07dc32240df9ae6349c55d8ab724021af41d880df103a10542098c8919ee25cc3ed89b58f7a263a4b9c6bd15762adc3cd898e903b16746b085971ad214e436c86bd15762adc40e8c4905d625cc3ed8981073633dc18d87bd0c9e3534059898f19124e2c443888d22a24534280867b17e62eb40c78427080e0d54334894b13231fa436883e2931f0c141078253049a12fc33489290ed526063d982eb07da10dc46488cb119a22bc421888910a219ec5d68407130233dc0a9817d13720dca4c0c6d915762adc18d864f06aa35340f180b304f125ce2ec83ed0f0626244b9897512ee25e4482888b229a234c2ae867b086e048c5d6839b080e33dc0d5831b01460d4c0f18278903b1b641f68abb156e1bd4380881d0fb61ecc46f8c8905ca252c67b839b125f10dc46488af125d252e3de87c10c8924be0a98373062620e246fcabb156e0c04001830110720f3c2df481d880a14e42ec86d907da1e0c4c4896d12e625dc4578905229a157433d8123175a06ac14a828f06a60c4c18d8cf70736054c9968370886302cc13d442f8106042a06fc3b10d7a349c49780df082a10c42178413191233dc3de89b5129e31244a587ed060a438206fc3b10d7a26042cb8d690b3a3584693892f0f660fb44c78c4905d6037c3de8cf702a60e6c21b89f311920f0440e40df9a4e0ec44c08597125e037c31487c5063607dc46f835492970fb44aa83050ed9037e1f686bd0b2e35a44c78c4905d616746b085390bb224bc3d98abb156e26d4644825913e60e6c67b87c10c8a26443f680df12961d942948d4d1aae02cc263827b09c6287e463888c92971fa418d85390e3a1b546ab80dd0572481c4498bf31086109c33d894b07c526464aa89910ec927ce2ec87df07da10dc4658843111219ec5d6840713e61fb47898277108e28160f1831306a927ce4818f1b271a211c4dcc12306260d5a4dacabb156e24ce494893293370c6c67b49819a4e0ec43e4892f8d7a0fb43ed87830f521e9c3cd85971ac235a44bd8c89082a0fb44bd8c890bb224bc4c78c4904b225543b2871d1aae037415c8893112e225442189031032233c33d938d086e2eb40918177080e26040d5499184b2176438e86d31aae037415c8893120625bc2ac880908aa353429485068acf0c6c2b3498f861607bc3b684bf04a925ee55d8ab7125225ea4c4c7830f521fbc2ec8d6092ab) (ReplayFast.packedGroup 6 0x1f6c3e185a08a7b1afc3ed453b80fa05aa18cc0930f0630d40ec80e91912312412c86250be20ca469384151ae60fdc3ef8e4715722ad420387a91ac2176437381ab0246355c06e892f107620f441f8891120625bc42882b90ac615743f781810d8e1c8c32985b10a7614f41cd88bd0632189a373c1d9065232246938415186a024c0748c491ae60fdc12c8e471aae24bc41e88411112233c373899b0c391b9e20380a30342371210ac42704291b7618d895481d32c9c0748c688c4b1eb46b944e184b22fea1b6c0a3020d07660498e2303b10b9e09b8d8d06b20c7c40e41d99ae6024c0e18bf30126101c0e184e103b232247968c351892096417083f70fbe061c69b84431ae20b9c4328889108e28146f142e781b225140d7831b028a0d541118ed083b3024c0e18bf3186a024c0e184e1189232246a58d731e5a30d462487830126101c0c681d905ce21944b78d7107ee1b8c4c442e787ee036412c82e1036a06bc6b885a3028a1b8c76887ef04064dbc4b641d998920fdc3ef80d91e5a09641708187128a33dc4328869029e0b9c42388950626076418b82b706da189433289910e25189617082591e5a0ae415b867f0c4a253482286e31ae1189684f90a30dc61b9c36e87c7156624c4312909c9a9735cc69bc1c31e5a107c4a280d904b20b840c387df07ee33dc0a782e708763b12463c86b0785138604981c317e634dc36c8f3d0126231c20384e1061e110c1e78411083e0d540f18c8904b22514432888904ee0fdc6b94d378126070c5f98093080e070c79e8d371912096479680d9061e110c20f894510d2210444a82b90e3a1d9c3608e3d021134de1708c88918f024c0e188c717e52ba62d187ee945f115c2ac85af09b928ae126825500e2468a463c30f191203644638f3d04b21384049840703863cb40518c350886107c4a28869112a0adc1018a2b1082352c08486c91a6d28ae06c8f2d04b225144348895056e080c3c183f70f5a16b42f8883b03561b241258083021125162538cf689c3138464448c7861e024c64484070386110c20f8d73186a31241fb8bf3186a3cb4624825905c203642d6883b020d1eb67ab8d4c89c330d41708c488127024c5d64459918e138a0aac44308460732074c2e505c2308a049cc3501262ba420487ad11aa1fcc3fa86d90bde25146244093986a2ffc6e98c8505de02bc1fa8a2f14562ba420487ad065223543f987f518fe1b642e685ef0b8a31c442b885d1082222c47884f909c6042c270827b04f24b4c2d7809300b200c422c83c103c60d641aa81230636318c0f5886f268e002c07481550229374e57484090f5a23543f98e090db2374c79e894587ea02bc1708259128a3cd66d2827a9ba71eb457484090fea17343f986d91c12235461a8bff18e202bc4a2885d11e24b4c63b4bab84060e2a574cbad03a632241fe87ad186a3d3c6228dd306360d541ab81e302462ba46238bab07ea3cd2574cc4507f22ba442e888b189202bc12c82749ba732247a783fd0f5a3cf46b98259015e0fd461a8c45030a1f7c4dc885710ba222c13a892b03c633cc1aa84191ba53cd612c8f35032d3d1e3e2858d1e87181c0e04ddf88463d0a3d6c1d3175a377c3d68c3519123d9c6248f47015e0b848a44f6781ba355a7afc85b10a205ea6efcbad1ae6377c7a78f3d015e096461a8c45137221744458f5b925635c27abc3f7101249dc4434f4f861e3d3a7a9c60702c607027a7c1cd084646826efc1cd08460ff43c18c351e86377a7a5c41919ed2fee38f8bfa9e8f17146b04f43861e110a2d6c5ad19ed25161fa85c512893cf661a8c48988b0ba41708c449e731afc3b64f359b4a09d2173c86510d2211c44a82e69bbf321c5af8bff190a377c2f083f90dc63b264308ec8820702bc0814f2d883a2fca32fc6650cbe1d925d5cc47015e2eaa61acc351e5a3cd43924dcb817a0a3c6e580289e6b1e8c61a4f3181ba041a796ce9d03a53ca634b87da9e4b14e428bc6010a2d3c6e12d82fd05353c5e8a3810a9e273ef40c04f018bb63c02786c0f70d353c2639281d29e0b176c1f58f018256066a77bc06d00e20b42779c42703a13bbe07d8fc89d3b101418483ad088607bc1d68309080a0f3c1e884231d393bae382833fa0aa110a165c7e5080a17cc39292e706960cfc16581aa9dcf04ac9c64ee388420bfc22141fb880a07ec73c4edf8c6e18f43974eb187f20bda731c3f915d130d67318d271d6210e47588edf08460f441e784051dc515162a287bb0f3630d2771c1ef1d393b7e21d8eb09db712347ec4ed5875a110a768c31b07113b36042817e9d63398c69383ad1d613b264bc87ee9d63398c6938eb1080a110a356c6ad0c893b1681d894d21253b061eb82989cbf07bc20280430082397a429c84110a53ae61f185c701413ad600780ee820712248a3810286830d041f14eb3880a07ec09a83529d630c2418592009d4b01bc0b54ea3843a0b4a74ec353261e4592749c255049a3a36038927c9d0b010c1ac4e63885a398a740c217071508560af82149cc7398c900494f8e02253a73cc0c1053139d60a281c09cd31f0c0b1838c9a6f020c042824f0d8234da731c30b03de074c202832901be0ec435f8dd904aa01c404680c10086397e8b283d706a5396e0638e2692ef17b44bb42b382a60aca72bc92f1aad38ae18d81fd08be)))) (q (q (ReplayFast.packedGroup 6 0x1212087c40d021d471620683e2a36f0eac1c546b983e60a72356c6b90d5946d614c86cd0cd21c4286bc3f121ae066a8d2c021003603ba8d0c09d09a5466600f801901e5463e26785caa2ff45fc424518587e204a4777ceef10913d1e1f8819b22fe3d1a8c1c323071545ee17e820f084a45d28b4c5490f01459e995824aa2c31ec43ed51538b3a02328a6c7e7064a0f8a8a5c01f0022032a8a4c01f019544fe1ff90369bff37fc5f943c18782073273ac315072e39d288fc12d17410dde206837687830f040e950e183b6077412650dd8c561ce2266c5eb0999435e0978e68a19707c4062829ca1930c24862c3ff1f19430e190838c87830f0418483ff08463f2285ec7030fe142e62098cf6913711342288343113542de010801301911c262f78708a14712fc2974dc1849a3704129509f873a349a847c3ab211e19ca1e0c3c103a5423e9c183c720ab1f047c84ddf8bbe4b4a1e0cddf07824116201903788420c0c7e4c3b308853ef620187f48e131c243cf87f09f2317bc3fb87f50dee1c248ff4ddf9bbe07327c6c41f190b0e9c2214c4585de31146424f89842e0e3a7c3c68b0c893dfe3d087f09ef700340794ddf9bbe074a7bbc0d51ea7109c7a94f73882a349a70cc0dd12d11a369928da50d19377e62483b30782100c6ef8bad07823224057808b05c2331c20182591c313d2e7a58c8885f30be40cb4e1987ea35c4094819710ba222c70c4f6f842e0942749ce9309713d6e38e86d90ecd3ca620d88af22a20dc40d7820301aa0b4245fc0db117d3a4e1eb867287830f040e646258c4a216a6d1c39719ed22ee02488ba87830f040e94cf3882618721e0cd7307820ecc6798da317593706022938899e7108c6794da398920ecc6d1830f07ee02bc4dc885d1082222c35f8c8905c2096479482749b4731244dc885d111602bc64482e104b23d6a495c20f044224ac9c14cf38606110c1e383c90ce624ae0db84b8878331241e0808b1b820f041d98f6f07ee318c5bf8da305c20964057885d111624ac13d827519e61b640f186bf061e3a4c3b34f6f862a0f046448f4b04b22eb47a7c3f70fbe061417c89b8878331241e0808b198d0f061e08bac9157215445543c187820e6467b4f2983c610bc12a43c187660c0c1e080af011604a47a782ef1ae10f0618189b910b622a442e888b015e022c35f81291e523d3c1e083f72722395a1e0c3c107ee1fb413e4f299372216c42881291e52078c12a808303013dae3c187da9ecf086c16842bb857608827abc6d92411119629484648e4710743914f4fa01a23648314f47825e4daa79ec5e11091066e1f885db025e066a51ac41b14693ca61f989b902523bbe42d88a9066d3b260218019027105660ac860106e6447c0d94eb9860e466273ac43722c20ce26e0ccc516e2315c6078dc1196939a68bf833a8f4b1e943224e578bc20fe476484889c8f008400980ca9c7b012c02483529c2b084c16d435ba0323f4c07d9040814b02941ad4d8d8112168261ad00d1dde40ea049c6930e5d022e0458e2301252fee1f4827a8127074c1d68092964f003409d4093812610840458409230928861ab804f06a925ce00b800d019913ee21091848687008c00a80c8863f1ea4862415f9b921fb46e1408b8116057c0498305240102fe13080bf2179087e2098436834b03340d5415f81160c0c049408b8762022a09ac1230355022e5fd8a210116024c0e8831f043e0c6c0af8425080e06341ab8135026206940d083430ce606dc0dd84b907be457a1a1c0291896098475c431f843e2aec18d8407084a06345938972843f10940ee93af036e3b420afc15f250d022e0458a21240107fe33287128117087c5108e1517f6022c1a1809303a20c7c71e80930e5a0c7418f81e112521ad40ff8c4b1b1907fe09a81ff06b10d0e0458a2103a2087c18e83d703c238545fd809305ae0d0c55d8c4a868704d40fa83588117024c10f831f0f4e13ec10f834307ae28840e8831d03c238545fd8abb01260b5c62580c30d7e1dac12a808b0a5d0b1e3548f28843f38545108bfb0126074410f8c35058e190471ec62f09f50b1e5108bfb03a2385410f840706ae30d40498131026a037c0c6835503b6312c39682c70c5a1ad46c6cf4718490b1e396835503b62c9c32286bf0a8a264413082c70b4236340144c359576101c1aa81db06ae04c409a809318964e9416a82110051087e04987a70f36087c27dcab7157624a210fcbfb1442074404984071c2a06345938c351576374c3cd87a7080e191435487670ed61c6427f84fb018606ac0988c4b274a0b5410f80289c2b288499a80929ba7077c0ee82d29b8b438485b82732019363604482529a9719a43894d3784260b525fdca2103a525ce18d87a70f3625ca593c7e925bd0b161629268956b18cc3894ab382be056c0144a21812628161fe91989337106c4bd49918fce28824c4c409254125567e7903d01f6404a41fc0d51ce9030e2f884070185024e1d88092903b151c2e547ad880e04d470a4723a2a222440d782b7028a080c1c443838dca0e0a373c8670c4b21440be438381660e0a2d8c78302464e3218cc4271cd1037e3d48d8c8127024c71180de83b306ec25540df986a076407480930652322418c8d731a4e037c7239201082a0fb42d88437119e210472b45b1880e0e6c67b86bf028e) (q (ReplayFast.packedGroup 6 0x14144c750eba1d6123c8774fcb9fa23f2c2468fcca4ab1ba4812525385c230a2926c2e505d6300a922c3cf078a0d5291ec0b30f4948ee00f80110199046e08d813aa46b076c91a4d9f880a0a6c6cf829e95c317cc2a849778ba617545704543880e25da099c54302652b5e2ea85d115ad1b760c786dc92d317544b4487390e61bb291ac1df053548b62e885cf1a092a962e985cf154948a636c8002a44b401c8be8af4a4470bec233889f0cd60d6290fc07704a5486e3309310a42b2e2c68680b11651484e20e8c64a423101c6f9835706aa076c6cb52078be2141a8f8c1db23e104ce18e8132a40b1ebc1aa49f3880a27ca8ffc5d30baa173c5d251f183ba092a8f5c843102547663338466931f199c4c751d590c606ca8e8c1b70241473e24386350a95471e03a80771da1447e1708c669f7f101c0c68c2ba2da30ac1f144fd805a040427e4d458ba617442e78d448af317e42bc4981802e26023d2c6e907ee3efa3ccc7990f493dfe2f58f7e8d1b02d4372868ca13f1074280437987c60de41684c858802321284ec21704a5410e322801504013ad60368eb5011908861d5820f044212e2818c66904013dee1cc90309ee70d948194d9b8762366a73cc1f11cf13dbe020924e9e53003c7bd4dff801e00340784d71803e0064077477ba2be1dec2e5470b8e161e7c3f94159862a106c0ac4b5588162d5246fc14f1e5113d606c8482886304a488f442f8f86059a1e0c4031f190ae618a90d68507100c266415b87ce0cea044c089085a022c663909f011235c4178808b198e0f9c55b8abb07820ae4207872525ce1e0c3cf879702b610c4644828306ee096c37c86450d62084c46f90b919ee10dc73a88cf03c6210414c824f014610ba141c40f099a358497387250f060bc40458cc707ce2adc55d82830f2e1e7c3f2909d09ea3e42218c15b081e13346b092e70e4a1e5c3cf87831ae20bc40458cc707ce2adc55d842d1ee610dc4658889114e10c41bb86f90c8a237c67b83151e95237e35883ab042e094c7b790de88634b9c36c87250f3e1e0c20785f3156e2aec6638c49264a028c05981ab1a9a048c7c8833b09ea0c5467b415b881e13346b087250f0635c4178808b198e0f9c0ad8283a172410c67b415b811635c4178828305fa312497386d9198e0f9c55b8abb1bfe0efc20b8bf311be056c47c8d4d111e10c26ffc08b1ae20bc41418cc707ce10dc46488cb22a223bc6ff88df85fa312420784cd1ac24b9c36c8ab71576355c0ad8d4d0bae237a141c7250f064b9c20785f3198e0f9c2168c8906223dcc14784370356232c09188a706760c541418cf6a1bb013c14c50a18642168a84ec425041e0eac27a8dc11af24ccc169508f83ae4d041035043862a10dc82188caa1130b0c12a4f6f897e14da141c7250f2e1e7c20784cd25ce17cc3f283ab031a0c441458283051e1be40e881ab084e45b41f18321027e005402186450d623dba196c65924310226044832d1a4d41568448818a0931eec3df91aea087229c7a5c12d06753cb615383709e1b1f6c2c987b09d8b165c2974de38d2a48926b7c90d0af533d60229216998b04b49c64c458c524372196c32d07812eae12c83ef108d2ba638385f4865b10041878f8d011640dc1d986bf065a38242f9872525ce1c1457481ab0d92095412680431d1a01c44634ae98d7e0b0c4b98255049a01044a2ce8d118f023425f876a865b0c3c1d9840103863e3481b8f4b0116331c6b98c8917e633dc3ef83f301b2129c0c3832c912f12fc98d481987e61fba2d6c315118d06ee31a92ac81130ae40dd808903a1168e1d5867281130f04207808906123e340459037076635c46638c8917e6168c67b40e1903209ea044c725081e40dc26680891e961e0c0458c49198e35c46448bf319ee358417783ef04b20c541cc812d0b5a0382449c39906750e0e00792cc8113103c26683b3206e4b9c3928665031a022c20f8c8505ba312455d8d7119122fcc6b08f2d01b20e0c6a686f7011121ae0bb938c81131f948b684cd12963e443588217071e46dc08e80890b163c32044c1670b42003404484f3a7120942275c0c1035506ee1e081c31a4d056e10783ab0e4a1e5c20784cd25ce17cc3f2908f1f2241540b1815b0d620aec2a585a1084e06340dd81b70b960ad416d80bf09d613cc0928ab30356010c26144f587561ac410b8253049a011410042b98782471c90083c10802022c5f9903707660ae418484431f1a104427a8c87198a35bc67a85a381b20ba40a783991d8913d60c3808b0fbe32246638cf701b225141f9832d862a053c1cc886510ce211c4598371054e3b1215ccd730782100481b8c891e5a312412c83f70116331c3ef8c4517e6061c6b882b919ee0c54423886512890ae620090371912022c66380d905721b8c12c83f70766061c20f8f8d0b460cb441e8865021205d40d7432d84b20fdc3ef8889108e0cac6f142b98dc609641fb87df030e13d415c8893112e22244b7886b1bc606d41968ae88b4703643a185a30f1a35842c98d69209218048218bab090541266b489410c020544241909d175702143618d388b47168c3e190a120861f1c82445a38fbe061c5d581af036a05142d1838d0fde0c4c9114bab90ca21a4423889506262eac15b50a19ad225040a890a1213a1f1c117838ea38f070c9005171a2e2) (ReplayFast.packedGroup 6 0x10d412082271d9e08f47888e8f06ca0f541ef8239008a000424583db07124af41688ef11c6a0aac1e6844318b912de000807309164afa251c7e911d108160008183891633d2000c2410002060c1028f488307000412084a30e6a08f478882271d9e08e477881831d1e4874035868504d21b144a392a70fc60a941af8e410ae64abc7ba4205800209042518735047a3c441138ecf04723bc40c18e8f0fce12dc71a82ab00c61f8c10287cf0ce20d7c8eb8f7c896f09041138239047a000477884a30e6a3c4476781831d1e47ec62f41838fd2019c9788365254e19c41028db11ee90006251921d0e6a08f411c822707aa0f6c25b80010712060c82e86791c3a39fc70b8f851d320d9c36282071d0e0ab425683451d293e161c88e8700d609a44a392a7054a15cc9578e949c3b19e43f4806725e24a5410492a71e323c8c15280608307089c1ed83d5047a00041c48239094612dc90e80450fce39dc0c193191d8e01a43b784791dba15cc3e2868f261e387403692b51d95060e0228073095a0232000c227047208f425184b7263a24dc8c380010ce219e40c193188003089c11c823d094612dc39a87e700023e1482e820925aa0a941af8e4123964c8634a91d78b1e1f128e5d21d0e6a4a9c96a835f04120a9482e85c70fce16f42dc85c323961f14347894d23ad472e2b98479129a38b2720c35f047a39048a9c94d1c49390625187350f9e25347204f85844e33d425f8eca91af162c7c2418387b60f54113823d07220e2c22787e90fce076c98f86451d8619b476c82811c9a162c0c1400191ae0e4446b8227047208f425184b70e6a1fa4000806b22a6472c99082ad00c23d42990c20706be25328e5c3df0fce0f5415282d3040e1a3c50ec35f0b1a1f12000c227047a235c0008239094612dc98e8937230e0f7c1ea8a1d05a61a3c98f8ec315ea1a3c98f8ec31d8e019470e806f0fd21f9c0ed81b7249203c43978de1004624a426d86691da5287676380652396387246bc227047208f425184b70e6a235c50e91531d8e019470e5153a0ba01ac7164a1d87b60f5450e4e3b9e0e01ac75f48d791ae317e1ed83d5044e08f450ec38b10f1235e46b8227047208f425184b70e6a011450e905d1c820d9c7124a1d9d9612a490b48d787b60f54113823d071608e425184b70e6a1fa41ef88d705a2287462f905d055a23a471d4c5f8fd2387415788e91dad28761038a1d18bd235e1ed83d5044e08f41c5823909461cd41ef88d7040e25341698345143b12a476548e98d221ce246bc2a507b60f54113823d0716253225bc7351d763b848f48e7b096e3bfc1b386c51dd212b49ae44b78e6a3b848f48e7b0e6a0e442c68ee904d21b14152835f255e3be404892971c41128e11c8227048224d42518ef11d7619e48e48efd0d46193494d8ee4894724d41138241008a4c7476784a31e9212dc48c8e8f1eba12fc90b44b78482089c11c823d126a4c7476784a31e921a1403581db1efa4c84104888311d2251c2b98a1d0d1e4c7c46b84b6943b3b3c78883df07aa0f6c1698f75012238d47ae80f5036e0e247478365097e317a25bc7e90fce0f541ed87c50c8a0e2478883df079a0f542218435143a12dc16848d78482089c11e8935263a3cbc76788d709463d24342806b2642082444188e9128e15cc7be80450fce0f541ed86290cda07dc3e28f7907120a040378e65022e454c09f532184823df41138ecf0fd20a9415680611ee94c7e3f487e703b6113433786448947090425183911ef9128e1208227047208f42518f2f088a113c7678f110fd21f9c1ea83db03b61ecc341836707164c7c32286470cd219b47b88f790ee2423c7ba8db11d9e0d9c3418073040e220446193790f71423e15686c7211d4c7e767836707be0f5434882d31eea0ab42568c5e8947113c7678f110fd20f7c2e387e707c216f41ea85b907b6076c33784a31bc619147be838b0d220d9c1698f75055a317a45bc8b723923e0a98ec74f0d494c6633b86791d8d4c5e352873b01ed4c3e90e873520ba3b5c4ac8ec6a61b3d24797848f1b7d4c1e326864b1e7548661369218a60b4a4c82e52a1875e3ae291fc64d091a49d243fc6790d4520461998810810319e404048778256189478044e181c6138241ac4090bca4a82419c14f241a0e6437346178066194c95d40b7806e09ac05b8833106a185c43b935490671f8c05b883310fd467e016919e928f1a1491f491f89b600e44a3891ea213026c88492f5866a41b2593c019164d0cfe1ff833ea5df0f4422152ed83324bae47f860ca5cb100c3f94eab8b9e17e4755938ca5c7185481252df8bce06aa56fce6325ca06ca56bc4031c1125de2ea85cf15b625dc56b8adf0506200456952d18d1649ea56bc5d512ee173c56d8ad7259f1c0c7bf50eb8b2a0732873d0eb092612448734dd987623762385c40d0e1530be2e98c2e828f101c0a352cd87e24eb28b4c32522d10f761ee80030db20f2c14f52cb8062026a1c2c06b07094a5e03a92969d531ac475452c780fa4d828a6c19122994b0620a841318c94ae61aa937f06a506761fa819ca55b0f141c652a58d7e25fa947c5fd0bf22fc2943c56906ad4a162fe8aeaa503105c280527d80f6499a6e7c0d91b9d49de6278eb116b549be4aa80ff01fa3e7a930c42b07c5496e00b800d019143be34c8644931f))) (q (ReplayFast.packedGroup 6 0x123c75f83df07aa076c11d86631dc211ac359868705a63c641568c6e88d73b8475f87e907be1f9c1ea864508d60b4c78c82ad147511ae76f86c1150909c63f487e703b6113c1388f110cc63e1a138cebf03b601540008daf00ba0814791868307b60f541c5844f0d3a124c12982710d223c642358619a00e1cec39e89151e2911ae02e828d926a1cd4104882d054a454a138c64d0d0600046d7844500ba075c3f487e703b61914334866d1e2a3c7c30c8771126e24d449887350d8e082478c8f0b054a49e2102c44f0fd2171c3f383e10b7a16e4281858f0d2a378c24587c50c8e1aec1af820b1e21015600087e707aa0f6c1c48205047609c46d78ebf1e2239fc33c80551e4623a448c8f03051a14542358f068a2b19e402e8514923300046d7823b1e2223a433c805d0fd2171c1f085bd0b72076c226866f1bc63c1c48c85158a2a24d248cd31f0d1e3c6402980011b5e08ec78888e912321f2478f49198cf2192c3508f0b0e7a20bc78a48e9892612447818f070d2a4c7a02ac00104e236bc75f8e7f040a08ec78883cd07b64a5439a893500aa23a4245849309223c0c78387cb0b0a4a1c08948e981ca3c7c36481711ca91866326859189261a8a02ac205047609c47888ebf1cfe4a5439a89350cf200046d7830b05163c5402a84911e0e16443c38f1880ab192475f8e7f252a1cd449a87b30cf2015435085910e7a3c6225bc02d0c92276a138c205047609c425b8b7d040a09c425b891911d2186448a8675096e4bec39a89350f0e325230cc675096e1cec62f86a50d3e124c24886190c9233bc1b3931525f533be7658ec31d8e12747694c5f926a1cd497d88e8923309c410284b7123205d474a875b1d15246648c891518be192464ac1751d21317e33a869f126a1cd462f92fb192a3b5a62fc8e900ba254248cc6750e76245448c8ed31cee3b5c3248c950d4624d490e876f18bd32562488c5f8b223b1a48cc73b122a19d402e87cf0e6a24d40ba8e951d224ac424885911d0d24563f487e5122916463f48da8896f08ec0008dbf1b4e368425b8c5f18ba371c3488db70b22246262fd2950e6a24d40338679000225ac34f848b0c9a192c6d98dc90ad2044a62ec7e90fca1cec39e8dc3122b0a2c6a544b7a52a1cd449a867900021fa43f381db263e36cc326923f0d3e36dc39d844f0c8a19a46e1873d0e5e371a138c20504760f6c1ea838900021f9c13884b71b9a11ae34a846a896f23a448a8695096d245602e844f0fd21f9c0ed931f0c8a191c48a8b7d08d64b1474c4b7d82ea3a3a48ac7e7122a11ac7be49158fce124c79f846b8b121f12138c20504760f6c1ea8389000211ac98f8271261a245452dc49109263c9a48ac0010b2236da138c271122a296c6df8da71b660d94326820a94b705d448ac7e71d1e3a647438e8326321f142b98479255248fa235c00108d6369c474c1751ced11ae000846b0d1e373425bc1751d3111ae0008271040a08ec1ed83d507121f7423583651b42360c7478e871d2a124425b8937126a461c90e8947211617fc2898e8b11d23a0c48a81770ad6391248ac4b1022523a6248864d00664aec910853922b6175c9a44881822615ac7324591891600046df8da1091a05cc6d98d9d0ad6044a235c46b0b211e1e324873d0d3d16460008e8702ea36da235c67125aa1cd449a823b000212dc235873b02ea36fc91f869f1b6636ec3248053105e370a25bcda11d1e3a5424891ee88d711ac0ba8dc688d733ec3a181751b7d08161ed83d5071200041ef85bd0b86094c3e682050d0e1a2c169859108d63c8c76e8eff1d323e4c1b2878688d70f541ed838908d612dc1ef83d505a63ba47638f510f730d9c3c3c2ad18c912de1ef83d505a61e1c73b8369096d1e1e1b387871d2a31941568e7a8f0f0d9c25bc57719e111ae1ef83d505a60f6c1c48ee11d7e39fc7838f1906de15dc62e420583b6000412986630f9a1fa43f3931f0c8a094c22783db07aa0e241028a8508d612dc6e68f59091e3cfa25bca6906ce0dbc73f446b9b4e3b1c2478ec2840b113c1ed83d507120f3424584bd00aa110c1028ebb1cee3b7421a836914b508167b6818386ce29a202acebf1cfe3c1c48c8f228003089c11c823d0002060c102846b09160e4425b931f022615ac02a8f0718be3a1a02ac391096e15ac94d80550d1e1e1c7708e5102e639ea3c3d31926b21e1c75f8f191c764a9a3c3c7871cee05cc726478780d6245473d92a71d2912de98c84b7091a3a0c7618f031dca47a439a89350f924c1c9ab44b7a6322202235c20503060004245823d0472089c2de85c3096e4c642c8846b11d21e1c3dc88819e0e3ba47638e871e4e47a432693588f73122c2468e831d863c0c8f483650aee185444081730b42230c72c87b90ada1dc479d47879eb2123479f446b8b7a170c2c88045079a0f6c337811308d64a6c2a6856b06ae08045aa87871e463a640b98e708f0f0f341ed835707aa0e243c38ebf1cfe3c1c72a836f0aee32540948b7c8f0f4c643c38e771d8e393476c83690aee0ccc64a478786ce1e1c74b8e451d0e192c199877112b61b123c3d1e91102230c3c3857718bf05cc72e478786ce1f940b98cef192a1ee43c38e6e98bb0ab463047cb8cde1f2a474cf45091a3caa02ac6490c964c1c7b480551f05060e0008183048208e4778823d1e22) (q (ReplayFast.packedGroup 6 0xbf407b420b861602463ed86c902dd023e1388f2f0122122c047409184e23cbc98f868f1eea16f410581db0b721fa42e383e1089a378c7a487bf129602440b7c1771cc902460488e3500ea045c0b742718f92000422a828904e23dc448a87611eb90a262458503261909c67bc865704160f341ed827105120ca41ab8117051637f414691d30c2d0a3646e895725921534328428b8066136c91088e1104e243c71a858d106d0a2636c8f7908aa171c2dc85c30402013c0258e650ae237f428783330aae136c656427180660a2417e8dfd09b648844708827121e38d42c689408417017400087e70c5219a433681f90cde07dc7b88f791e5e09c47a4930d0d0a082c50e92d484e33cbc7bc805d0fce140c2c7848b0f8a0d7c10592d50c3e204473281170b3a04fa105c87d230e0a0430b8e650413153492e41838002021c245930d011f05dc44040638d62076c3318063014a02043f487e707aa0f6c98f8645011e3b1c3e6838b03063d62047c08f091e1b0c542418b9d5e251a047c08f0f9a3cfa047c08f1d85029601c80810002076c6df823b0cc602946d38dab07be0f541ed86890d0e0e2c6e682d30f72371a052c7e90fce191405287cd1b9902966d3808f87aa0f6c3d98367071629a2031c7e90fce113c7c340398102015400083d507b61a7412980a50316369c6d986790c9a00e46db808f00c636648fd838b1b9a0d9c104887f0d3e122c62e83451b8d082633c89350e6a081c152858b08c1023e00080391b6e19e43f3808f126a1cd43e792d51b9a0d7c990408f800200e46db807d0c9a19e42c5808f1b9a254434f848b18ba3f0c6e3408f8a06122c3514039800248fc326848d00d625446e684450cf2075c6bb81450fba24dc49a893d230e1cd490e820925aa11e484582a506be0d842b985ff255e371c04885130e423664498807525fa4a3429f8d95011e00e440792bb2442175c25a88c10fc20a043b9418b814a000434e8253010201540a287dd0416111c33b805f092209c4019864d247e239449b8935127a05dc8c38735243a4a2c97b922108f2021c2a685d70a72131c2ff81891182212c40a89230afa183497d8e4d1d9618540278117011604fa0c4c1890316361c0eb880e84e3124402f86771d860a2c79f828d04e21a92146c49100be19dc49a8735243a082496a8479054a0d7c2b992af1e6e02442308e2885174bec917828a8417029402a820b1e4e2214795428b8cf225ac138d2b10e762454799420b81020154326849304e20a341059187126e1a8c43f931923f63b72105c055010209c41468493093e0a2c1058ed905023932105c4930c9a1f9c02e820b06be05dc9908e5c893f193401984932442135497b854d00aa0204138828d0fd21f940278117093e0174105835f027e04ec0fb81ef0e321c6c7a681a1096e37d224fc117009e1fa42e383e10b7a16e40ed8ec71dba113c6f181f7027d0a36249864d07aa0f6c3d9867507161a8c49b8935230e1cd497d8ec71db201f41408e4d0b164772138c4930c9a1f9c3f2866d051a19d43518937126a461c39a92f725f61534138428d8cda124c32687e90b8e1f9c1f085bd0b721f940ed828d089e19146f186710d4624dc8c392f7051615341a887b0851b1f247ac420585124d92052c0a50102081414642718f620d44138428d9d9612c4089856b04e305dc7264205814a09c498f808100aa0814347858d0f924c7c338849f051a12440488619239224d494b81771c2118660bb8e6e893f124408b856b022612c47b28f690122192c71880750709081613880a50922017c238931f0ce2000434e825301021a6c102849f1f2a472449a873504120a948f98f6c893f19bc3f387e50ad21ec41a8828b82ee39c2102c49100be25444b586490c961cec48a80f71f060bf43648204814b09c4000869d04a602046d380a50ad2127c08940a580d64c7c00083cd07b63724325849f022615342b58d9d014a0ccc2c2830b0516370c30c8dcd0f9e1dc44ad46198fca1a3c6e38c5d0fda332224fc4b11b7509c6000869d04e236dc2de866f03b611342dc87e90b8e0f846f187db0ad2127c089427180021a7412982710c323d3448a87611e891866138808100021a7412983cd07b61f2c24f81130ad202942c2828b040909c602a827100fa1862138c6490102000434e825304e24c7c3388ec70d2a3d64359893712864c7c3478f510d8e1f247aa87ed0dd6135417d859d09d11ace98f86710c921a547ac868f0f0e3d4234ad29325f509c698f873b122a09c47638f4d00ba192439e8f510d1e3d644a8848b022615ac235c1771cb909c698f869104e21f2c146c1771cd509c639e87cb040b05dc733408180aa00041ea83db03b636bc75f805d01023c0c1388f07040a0e2c98f86911e321a2c788867100ba0a3423546198b16127c8dc446ba63e1a4478c868b1e2219c4785849d0f0e3c52138c0811e064c7c13886b11e2109c60408f03263e19c40008daf1d7e015434e82530d2a3c2c24887e90fca09c448e8f1505161d846a542718922017449a8735243a082423c82a50ae647cc78c8091252e3892040cebf000236bc02a82711e0e1a14247846b04a63c440408f190122389430c8075091e1a1402e9330810319340008daf091e017434a8081054a47cc78546958e7624543a48f1488d700046d782711e0e) (ReplayFast.packedGroup 6 0x39340278347027a04fc08b8e7700b6068404381011bc1018602e8039046e0f7c1e6866f00c23b1c765849d2556082a030c00100ba369c01c82371d7602043378ecb09620a8c77d8de109fa3b4a02ec039046e000402e83b100c236cc0488dba80c301740008039046e36ac0408061126a1cd482e8d9900c636dc03592a71b8e09a415280d70d1e373494a8da100ea24dc8c3864d091a0e1408b87d71b3a023c6e440d78fd21ce2031c05d000200e411b8dab0102018449a873520ba366433c806306be1f446e692951b42162c951408f891a0a02031c2070d8a0a941568db70946371a030c05d000201846d9866f010219e43f487e500c64ac43528dc30e761c4427b8dba80c7017400080611b6600e411b8dab010219e424580630d3e192c3eb8dc880c71d2c6dd8efb1b8501860008039046e01746d580810cf2193491f86a30d3e36dc2458745011e371a02ec0390fae020402e93070102018439a893501ce018a02ec08100c612440308735126a00e411b820500ba228477e405d80720204030888325161cd449a80630922081402e919f0316020401c823724ea192c14480911ed10256326849325ed018e0308735126a020433c8039046e1f5c06b931f00c602541d88090812b3bb47a28691012a3d9206bc0390fae018439a8935010208dc98380d7021a124c795410d8cf21a8439d805d1dda3d144b3818b1eca04947b040d780721f5c0308735126a220c945887d230e01740408679046e1fa43f280d7091612947748f27233e062c0198af51bea3d3426a8669052a1c6206bd3070b224c1c7728f27011e3cdc04ac7450d3d018602e8081007208dc030848b092612441d880951dca02447764095a0ba4a9c04a80911e4e023c79b40918122161204acf651e8a0d14718409180a60f7c1e6809080c719243258f831ed212747aa4061810200e411b806301ae0254086806112c10436019816e812b017401c82370102018c06b92a720ba19e496a835f04660a940868061012a3e3c71f84a31eaa253428a8e9680c3017401c82370102018c06b893d2516467c49a92a720ba08cc1528f371c5237c404b8061252a3a0c03a84a3251a3c9a030cf370fd2018479f409580ba00e411b808100c6035c086893d2516467c49b9187128624ec9838233054e417433c92d50832075c1ca87dd088a00cc57a92f70502154c2a7862103120ba417282e1012a24c418b87710f0a1e243768115099620340a488210a21045614584e3078623e41fd88610331025601c82370102018c06b810d127a4a2c0198937230e017498392f70a9e154c1408af5088a467c9258233054e4a9c82e867925aa075c1ca8623099209c414586db116a1e4418a828d252a05f44268095022a2032146c081046600e411b806301ae0a9c1ca867900ba4b5420c893d251600cc310831505ca11148cf8937254e41740eb87e506e6052428a880d06fa23f429083b31a2d0a2e42a880702fa0524406427189921164365410da60e21fa06bc67900ba08cc0eb8ee5006619340b78efd0d4619340198445126e24f48c3928b15ea4bdc140808709aa1534728804f068e04fc086880d01ae02a471092991bc905be32687e70fca0d2433687b10a9a4aec8be887e80c7020401c8237263e05bc03182710d2247bc77c427180c63ba44508efd040b19bc3f387e5069215a43d84063a63e19e402e92d506be24d449e928b040a3be4348868f1dd23bfc94a8e7b00c638844878eed24863792102c82d1c4224d490e866f089a19e402e92d506be08cc15287e90b8e0f842de85b903b6253473d929502a63bfc5138de31dd105be02e92a702de3d940b78081263e08cc152805d00721a3c138919f1eda08140c580e505123d841618df8851319bc3f487e5069207bc7c18e070a0a1c62102c081007219e402e92d520ba05bc98f868f040a08cc15282711eda4a548cf835f126a48744a3857301ee0ec401c823f046e0a2c23082891ba10a2e6ed828985861db2138d28b127a4c5a102d31f0d223d120b7c08100ba4a9c0b7893d2516467c1028233054a00e411b83df079a03dc3a9924304170a7c1d88584840b490c701416f80ba4a9c98f8053010200e411f818b02de1a3c4178f8082df062c02e92a7263e0814348816e840b4c7c34d849d1f01062e3a5891c82df4c7c11982a5262e1a6a052c1a11139023e3f483df07aa1a441a282d10e71020601c823f1d9e0004040808f1d1d0246921882f053d023e6df805d0fa21f5c7be8f7906de1a0c3b8931525a9020601c83ab076208fc0008237010202440478f5d0b161fe429d862900220802047c001007208dc11f83ab1b7e0ec40408091089e3b3c02e8ef10fd20f7c3f383d503b6099c0f986450d220b4c7ba808f0e8e28a2047c0ff011d02466df8f2f00663b3c7788f49261a1a1443c8e350fc603fc441928b0c4102060408584811f253471a408180a60f7c1e68055053e20bc7ae4063a43a251c2b992a280ab490c7ae403980020f541ed8055010200e4052806304a63b3c047838b01223d240b781170e350246040803900c63b3c05280550002094c0478f7d25f6220c945836707b60f541c5805d08e20244797930d0066062c0c181770ae626040b48e65036e013c71a80fb040a37f2048c0630072029402a80810002094c767808f08e24c7c34d820b0122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c02f806300d207d4040808f1ea24bcc49b893d230e4a2c57a808702ea135402b80591d0e002492c8e2c811f1fa43f392371dd23c1c1e683d5088610d44ca40819e9a1fa42e387e70b7237d4287891f04de136c7a88a03246d01a602f8063006a00147a68055007208a47a4864d04463ba43f487e703b60804821804b0d2637d448f8f5080c7017401c8223000a00d41148f49044a3c1c02a802d07be0f3414f86a5126e461c04a81750a9a05dc74392c91cb9017e01c8229000a00d47a482251e0e00b402a8033044600043f487e500be24dc8c3809515ea05d42a684d502ee3a1c38c8e5d12fe07c492e405f80ba001401a803904521a947a4405d800a00d401c82231dd208a47a487e90e761d140498f5080b7001401a8f450072088c77482291e9200b43f487e5020237d402d873b0e963d3433484ff0e21016e01a80050072088c774802d020237d41148f49044a3c1c02a80010fce1f9402d805d12fe1a9449b9187012a05d42a68e870f624b247aa85571cb9017601a8005005a00e41118ee9020237d402580ff1c5a0894783926d034211aa02dc035000a00b401c82231dd204046fa804b01fe38b402a82291e92193401981f324ae13542c386a4806b076c01c803503ee19b4334869900aa00b411282230452016c7788ee11dfa3bd4776805d0ff2018202ec7e90e761cf43978ef880b7076c01c803503ee07e40f9866d0cd201fc34c8055005a08943f4811100be018c02e805a80c700e41148225005a1a6403f811116fa3c4202dc07f00b6018c64a405b9cfe016c04792f310623c62031c06102ea3a5a030c6a5126e461c04a8281096e05d42a68e4523be376a02fcf0b02ea3a2a02ec73b0e961d143978f8080ab014c0168005007208947938f2b1e061a640ba87f91d05014e002803903b619bc01a802f1e8900d63f487e7089e43ba016c005007200046db869900fe42d46dd400987be0f5492b82d6800b00d401c8229000200b46df8677044636ac0298db30c9a4a440ed87e70fd200140008039005a08a46df80350012368402a805d0c8a009c011807b08ba05ac6cc820f12b2035c6e3405d8426085c3498dc712b211846cc40558cee1fa43f3857308f201946cc80550c8a085c43c405580461172004c005006a00e4000802d044636ac1128daf0fd21f9c1e683d503b61dbc6e686970c8a110c21a8a76800b00e41148001005a36fc0298db30c9a00d433b82231b5608946d784470fce0f341ea87e50c5219a433681f903ee370c6e488b70e9624dc8c382811b3a002423c8573000a36843b78dcd0f8a110c107843502be035c3b38d28800b461c1408d9d2496018408b8dcd027e1dc42a6878f08b64aec36d80051261002633b8069001208246d04053800200b46dd802f8072089411183cd07b612c40174035807208a4000802d1b7e089411183cd07b6122c2468db31b7600be01a8112805b11c401c8225044608a400083cd07b600bc016848b261a044c7ae80358ad215ac1ab8090805b00e4114802f00be11c401a805d11d6209c029802d00aa37f202ec02f007208a401a931f0d2e3df43f487e7089a19bc91b8f75042e084c3388a2712b21dbc2b98e3508c23a3a01ac039044608a40178ef1044a3c4402f84711e5e00cc029881f1046487491980351eea256471a8f5d1e222df41e683d5036e185422181d080a700e411182291de208947888183020203fc0bb81751eba37f471a8e651d1e06dc05240358fd21a4c39c872f054a0b3c39d8e3501fe4b62017c03904461fa43f3867709220174226866f246e00bc3f487e525621a9439d805323ee3d9401a8f8080a71fa43f28ef5006a3bb2017c0530072017498f86970432085c10987e90fce19bc2269237092219dc1118935243a289c2b9802f1dfe3be43b789591cf61184710402f892219dc49a921d144e15cc49e928b00be0204016802f01ca05140b58063022e490c73040e581ca382c3b78dda81cb03943b792431ed90206043817702ea040407f8063010203969218e8a810326040b580f3022e3842031cdd723ba376a029c03900ba014c11282231dc23c2c921882f1bda13f478a405d892219dc02f8039044a088c02e80631dc23c0c78f808103ea07bc8ed808f806624dc49e918725162bd404384d5020203fc6f692571c49018e02e84910cee017c3ee8063006603946c88177011d039604083510066124433b805f0fba05dc6c0808fa47e239449b8935230e487404a8af5144e175c29c855d098e17fc98440818cda1f9c3f287b10a9a48fc8be809480c7017479d817702ea3964741856d238101863f38697070e1f1202ec4910cee017c01c8225044601748e48935243a289c92085731e061fa40bb81751cb23a0c2aa807b022e499c0b588371256085c71487390a363cda02ec039044a0174248867700be088c019809515ea0a042a784d5114224d449e921d2516289c920808700c23b8472a810101fe37b494c8e2480c3131c2ff85d70a9a00e4112822304521f740ba80611b1239447768e7b1146013c08b8615124204fc306808a80c305d42a6810100c236046c192c91af5018626385ff0bae1e0c3ee88c1102a45648ad405d8c9612448c3893724e900e60008039046e020402e8ebb1b4e018476184930fae3b643e88edd01ca24dc49e9187251602542a680330502) (ReplayFast.packedGroup 6 0x71c00e80230c1e03c4052915f153a03e47b2851b1c6103e62278f44814b008c00e80f1153a02042278e2f01f23d8a016c02d1e8902060528abb010207140528abb0102179c0c6857122be009c00e89f10b3e165454281671562153c0a88e8a8ae302943078aba8a9f3b7c227801d002a11343ab808d001102060528abb1dbe1144226854f0a56178c04085090e0e0d0a2a7c0a51576005401180cb0a9e2a5c4eb80b1135d153e30a8df71bf21844307915e834b009c00a8023081e17cc7118bb3099a04fc0d24505861e0ecc0aa42338be61e8409f81aa829326d494040a59dbe052454b85d1014a005401189af04661d54282854f032a02c406585708a9f10b44eb854f080217f47c68a69073e48322b8cedf0292029411987550a0a1d4431e862f089e009c00e844d2042407c811848d150a15c438c83ff1f1a165c534816b1562054c80145719dbe052405282330eaa141436c8a9704161c144eb8a1b12362a72282ca97135e0054011851514ee1c1450d80cd05d602cc809423382922a5c4d780a5002a008c282851525ce12cc7bf89d70196295c1198aab016204bc7fb45059dbe052454b89af014a0054011857113ae032c058857d14360c341ff829d053e1db41e885048afb11340528edf02922a5c80f90250dd22b2c9b185eb1556115c5428aff061e3b7a2b8ca97135e0054011820b15963ce41868a1b019a02cc92a4569838603c22aad10321fa1234880420787fa081a2a7ca7713ae070c4f840a59dbe1d4c0a480a50a2a4b9c7bf816e8a7f2a744eb8a57054717ec1e140a58c7a18dc39c80a51dbe100c1d98eb882df0d2454b89af153a275c55585fb099502960a4863d0c6e1ce40528a97153a40dc1ff840102dd029631b863d1dbe1ce43ad81490e762a64548862f004e00542268023206e0ffc20083fd01a228544e8813914a2080405a891b02521b7c7f88fef014a3fd20b7c9d702de286a0a4cedf0c7a18dc0a487570a521d4c3ad8739054614fc28a42a3a5ce0a8a29fc62f002a0ecc81b83ff07fa01841008254829314fc76f81490d7e153c542855380c212922a7c515061e0ecc35f876d0db2182c2cb859d02aa0ff45658ab115560d7452b453f9dbe052428a863d0c6e1ce429dc401206d148606c82e1205d145656587ff14ed136e31e862f09b61c52289c173220914462fd860c821b043455f8a150dca2a42282c23f088513f62fe860c89ef000414d400980124c3227ac3f50d19136e2f78712899702c40af44c98baa0f0a25ec3ab270512de1fe8ed4896b40dc08a44a5889e11342529395091a12c62488fd4894b113c226910f00d24482251cf0102563c4a24fc39f250112768f5892288f310b44b2447187d611ae30688ff1e01118652189f9102626f222dc71d0a45116625e852e88ab1b0404643fb825a20ca1e1c60d11fe4b321cfc8630c190e160c685f122bd0df61708ff086c3054c43b4351825205f21a4c5d50ba2271a08ac11506ee0d44011863d04ca103c0c687e50c5e009c00a86411c46080419383e3076610ec1a44351803a008c10592e7022a070c077863d06ee099436c85f3081e06343f28027002a3e3420f82dd07c60c4c18d8283027e06ac051835113d6269c5198a11149a2a8c0c3841d01b209641f7812d1c1e244a1a8c20b25ce04540e1840f1f1a107c3f2818d0be60ddc00a8027004618f413283e306360a0c09f81ab09fe0b7451d8351131a261c270899c86a318dc31e8731003a008c077926315390b2e20e84f4822b082c97385f3081e06343f2863d0c5e009c3208715061204540d58287052a0b2c7c6832707c610e41a4c01d0c6e468c00a916714550b2e973840f0be606ac14a818d068e10e416543479bde110a08ac20b25ce18f4317871506121c9420781a1004e15b43eb91a90229082e392840f0be6082c0d58027002a15b4711813e868b1c0c9734317881a1c143f942a7881a42fa151c377113505262f78148851b066c87c855c85174a040a886e685130e7430e4281829e3dea138c5eb04d31c149b142379fe63fc47f7833104da1fba119c027002a04e2111c603030e14e45669280841b468c129420b802a008c56b8bb30199082620781aa840f0e8493841d787fa075a102c5ef131107e63e9825083af0c6c1d0835683170c6c1d0841f071106261d88d7c8307036c082416f8dd2246a0afc12b25d90526228844d27090456977829882230bfc8c0410d821a2a3c3748a10821b1b843718a0281cf09cc07340ff91720e7a073c4db140500c6018872901cb1964198887512ae1e4206bcac5100229da052c653007e09b4439921881272aec048cac50ff62b2a047c5ef0fe9021e1878fc88103178c9d1406989263b6a031c31b080a4652030c01d002a023202fc301268901761fe92a080b717ec54e405990b624142ad40578c5218cc38a4055a1ce3f2a029c655243100e62f28fbc806b1a4c39c40338a724c249c6402f9a621c7c69d402d9b76123c795400994b636dc2468db2800b075c3b8836f0c4e4d3c106400180720024245929f0012001401c8229000236dc7a484931e8a00bc7934009800a00e41128229005a015401a8f071e92017400486690cda07e40fb8f4d1eaa01843528937230e0254140854d24ba3972004c05b00aa00e41148005006a3d2432682231dd20894783802d0066)) (q (ReplayFast.packedGroup 6 0xae234ac95524de3ea40808fea8d1b02cc0588b5a8d131a247e0909b02ee415a344c6891f6e05d4836468982e605c47e9467185ae374c28d466d802e003406546698c4a398a331c5fd0991196e38785f48ca7177c09580f108ae217442d88f1120a137c2d7855a8a4b17fc23985248ca30b94798464f8bae28ba322c085030119061db81088c7b007c00c80148c6f3a9400892168c5f03d47f446278bfa373a311c0af1e6a4e62310d38d0c421402146c5db025e0a32310c90510cd187e142829307c518661b4836521a1185e84c83672119182604489a2821f1034087870b23121be41c2407980f246e22fbc6bf0ed5171e2fd8bea8b7f0f6c3f283cd00020d4c3d845bd81b6131c0d845b98bfa4754306434f80960a441a793888aa301344c7846f0cd6154200ac0152421164600a89f28b1f00546f9458d802a30aa2c3c0151f7d15f600a8d968ae300543cc4569802a2aca2a9c0152091153e00a8f9085cf0054173453f802a372a28dc0151895145600a8b4e8a1f00546bc44e7802a38aa26dc0150b7d136600a864e896b00544ff44a5802a46ba231c0151251118600a893288bf00544a54459802a4eaa228c0152769113e00a939e889b005437f43d5802a3aa21e1c015248d0e8600a9236870b00543224029802a00a21a3c3fd068d0d261d291e2868719d4325869e855b15ac97f420d808e11a20d2cc0d16da02d465641938326069460586e11821069637486e3195d064e6588c130dca33220b7c01523e21ab20a5c00102963a8475b83331c91052e9158331066a395208acbab119503e66aa8c830e3e35aa017c02f18dd03c6095819881af005414f829b012e46c2052c015084a096c18d845f165a064c1ee8e3d0052471c7b3406187ae0f241a94027802a052c0034023802249fa00ec90511e5005600a8abb0046145406b806103a5005600e8015014a167c0468a850c2a009a052c6110c2a183c8af818f0149024636c808181664e82030c40f1c120692016c7c30979009e227844d0059008e07c8abb00c2009c048816f0102007401180f109ce04540e6416f80c2009c07c8abb0122070c141837702dd039e20f80e684170e848f1409388420bfc8ba4061804e0c341ff80810c6e00747c6806123460ecc35f876b0126094a030d13f004f018401389d682870c3c7c6405b876e1832013c0f915760184013814315ae0d2402d89af0c1a248c4219397278e0f0c0af846111aa282a02dc05b1575050e07c8abb00c2275c0a185d50a7d050e01384b309b62622013c0f91576024456580f9157626bc03083430c5e009c00a85d313ae286c9cb80af07f221844bc830f076605541fe82010272295c094823681cf0e849b6406181ce17cc10582ad0802018431e862f004e00548c487250e2a13fc0d5813f022a0d2c27d40e7855a100403080e701f22aec31b8027003a005455283d5028617c41c28529135e17dc0468a85010a1834493884108a213fc3ae876103563e3409f92a1075e0832228c08108a2113428780a302160b746fd414387aa03e455d80810c7a18bc38c89af0386118c35e805b02861162231c06101f214ba22cca9713e2286c2b78a3a855b070c0c680e70bda457c07c85930c11043618783b325b5024e00e8015256901ae2018fc880c301ac08680930a360182086c0610a3601ac00a80230192114422692070c7a18bc389840309690186542806b00c203e455d810d0bde0242086c06b00c20434252863d0c5e114422685070e26100c26c410d80d60184049801d09e1024e228844d0a12136c2854061950a018435f84a480d711340868553222a113c8918459012601ac11a854e80d704342a9844d222a15a404d865b010244d4227912308b243640358571048e43cc15692a710fa47349aa90252512413c16a84628ae311340868553222a113c89180930a9d15a60868553089e448c226911508b2024c120854f9fba123c2a745538c7a18bc38a86bf08b318f4317855308b21c522a9c10d0126113c2269123222a44b4246854f94f227f400a8023019a49ac4cc410d8126020436c810d0eca154c2a7410d8db202042b487690db204322b4c6d9061e043608687d325c9153e4fe8a790dca2a02049c63d0c5e146c38a80f901264b9c9b185eb0a9d116618784588a9f03e40b78aba8a370c3c360845981021daa1eac0f90125039e3f280f901ce11641ea809288b3039c22c87e501f2146c29480928a370184226844f00122a1222cc45901f2007401185690a3603e40738569010218f43f2862f0e321d9c1eac3cd07aa1d8c3ec84428a370c1c07944598fca03e4049863d0fca18bc28d871901ce0c3c07c808108b21d9a28dc44f01f2146c716854f1e9a15a4187844f00023a9c71680811ea20f7c1ea82d71dd209b415789f48ad31f94049451b81ce1f9407c851b012611347148529150a123435f8e348a372a74228844d0b72153c28780e70fca03e41a18093089a020428d8f37003a14a42b4848f09e2371a2b4c99901b6070c4f2454f889e020407383df07aa1f9431e862f089a1c4c3ae87610a520b5c030800914f6266406e8a2481cf02042278f651e8a039c718851b1539039e073844d0b721144284801d004615a41a140e78fca18f431787191ec2005401180cd0002113404d8f2b01ce37e227bc3df09ed03e630886150102) (q (ReplayFast.packedGroup 6 0x3ba068c19f01a21bfc13781390c1109be0cf80d10dfe066409cc1391c11068e17080dd12d1067e37f86430df210ec35081cc822b0ae44f440d18fca18fc31881a3022a03442018643087645b42dd93630e2a1d8418391a517c904e620781d281a304540d1863f03ba076c0cf840f041204e41288725069603420cfc6ff03a506661378a7282731d7c973411583461bfc0ee8013004a020c12186c502462a4c0cc808b141a292409c80b30d42104421d8a6f03a20e7421381b9085240048058deb1bce18745308a2d06d604520ccc2dd0dfe174436f810b107a210442188cf0332067c0e987191365067e37f85f30d42104421d81d1084e285c539861d1312067a36fc0b3142d1b160d1824301060b7436f82090d8a1c6c0854721861e074a38dc6c50dfe20f442187210e3629244fb939913751c8654589c5140217540ce471b907a210c37f87131366074c4e687198806190c27d89b1136e15be2fe856e8e270fc417b46df83c2076c99746c58dbe1b12387c54b1f891bfe41a814a8df3077c0ed84030532001a321c18f0fca190a257c62701b212ba376c1e103b610141a946eb8762052a36fc0af0162280224cc08509311b2e3e887c906b11ab629c828c8c33167c04646178bfa48322a6c2df086d14860d189aa887b17bc85e41a3800e29cc2a680070762052c0e980130042068c21e840f0be606ac0668e09011209be4008ac08347153400383b10296074c0d188d904de034421e426f8a9a0ec40a5826f087b2adc217c7ff158d09be2a680070762052c7844233815e065a104c5f30411067e2178a3d073a2962068c013004a08ca003c007075a03420a0c141033e185c849419f86de18648674141a1ca186484c40d1a3e2001c36f826e800f001c2118141084227744ec80d113be107c012801b02ca067c1708982833f108c20f89e10732077421c90cf21c2424c871836f0f8e43920a0c0070842285c20f8a650846006c0128165029e28dc00d802101de14844d540d181a22b1c0a080070842107c20887df033e061c5298a1714ca28dc1f98259062a211c43286271355067e003842313d905060a58ab681a31e0c39280130042001c1e287f50bde034401282830282108420f84230822285c5298a6513da28dc54989d3154e0fbc18a818704b2067c05a812f10ae375445e40078766001c1e6844284df0eb487040078026077c00d81e1004209bc20186a107c6000c00386d90fee0342137c26f03be006c0f0843d0d9509be356826f0dd6283c50983fd02961fec50646eb8d7e4382137c26f0d591b2e1f1818d216e001a137c4010d96076c85b90e10dd61f4c13746eb87fa438435f84010dd61fb44e780af13511bae36c81db0dd6371480287ed0662293a375c7ed0e9a2af2137c6eb04e609bc85d46eba01209b480b46ad83be078435683e28d97000c8b686cb0dbe10f487046df8026006c99546cb887a47c2356c013003600840c680c9000d1a5e0ef81e107fe48d491483e28cd31c3c20692348c87108c201916c86cb1bac56342b9934a036451841f981b6041a0a5c1f90c62004c0ef80250c86078415c81c90272166c3d88669088210fc21d836507c6052c5294669857218e61d9854d83ba004c00d81db22ce43821c9c52d15a90e267348e6285730ae42cd8aa6857307e43188013004a190c2a687b1027e1b2c36f81cb07260ae4213838914a60e743c68638871307740f08a4f0d2e273c1f88877028a0e2215cc1f90d961b7c0e583930c62190c2a687b10b2a0ae45278697139e298c55683f106c10ae6012801b02d6004c2a6813f0bb219a43c69059057226fc0a989ca85733c1415c885b14be24149c64669937628f4523842f02a619a21c9c54d147e270453886ad0bb61e3442d8905271a29b41c98a59085e1b9e18a8f46872707740f0842702c61f0c1c946df8d96004c012854d027e18c432181f90f62006c0e28a530dce29c44f1878d0dbe1bb482c859502cd1bb60ee814502a229b41d593288dbf278c00d802502ca1b7c52c46e7958e27b41ce878d0dce41c2375c7fd15811b9e00d80250756059453286df829e4162365c12d14a518e61d5907083f318542cf80130036023436586390b2a121c2cd86312622009409f86df14821b6c09581f913751b7e2cf85950b3618c40099311003618e4243808d0c2a04b436d8a7f0a72265c0fc89c30d660a343c1913d13f602bc7fb41f98b3e004c00d808d03ba076c39287d703f11b6e7db9079091e41d2365c59b004a1654009813f0b3e006c5228a7d0db6279c046899f010a07144e486b302521b2c7cb46db953e006c01281ad02a2059c53e8013003602344cf80850c2a3f02365c0af016228241bb8a868d8b26cc05989c48d67004c01080c906ee391a356c9c1033629aa1c4c3ab071110be1cc839b147d0d96009801b004a063c0c686a3027210bc0b286ad06ca277c0a78a071d110d96012801b031e10bc0b281dd03b60d9475e8e9f1cfa394c1b783351e421f2478e436583ba076c359832f1ce60d9474d46b39c960d9472146ad804a006c0c7842f02ca004c0c686a3027227844df8a3d0252390c0a890eb14bd10be1e9818f03ba006c01281e1085d1a8e009802503c2076c1aa83530f5204ea350c18d0fca103c8b646998bfa180c6ab442f871210bc1c54697949e0e7453842b9872e) (ReplayFast.packedGroup 6 0x137e1df8da517f513761d78a048897096c17e865a88930c347c64447881a0ddc23391d90cd61fca222c6b70ed9066e37e92e4803b13941d984e50336111c2228aa915921fec561801d0846112450c83ff061a110a00ec7df003a111c2ea89ef0bfa15843538123025229543d481d6889326b40cd8ac9088e1f7c00e85d5030a112c22489b910ae13f44514445833600743668ac88337139400e84470baa100c141819b10ba216c47889051552111454a85ef13121fd452a878309cd111600e84df1359066e27282831552007422385d5088a11240cd8a550966262436c85ef152a137447989050ac60072272ca75088e20043ff86f9003a111c2ea844508922b2456185eb1efe235496782a70db2295454a8a19259a02d4272885c8df31be4554475d8f7e1eec01446f98df20072359c26108bd158600e81850896112435944e7803a1114225812f0ac10aee30381df038109fe20784e704fe0aec10446a7889611244f78a67030e1a9c90644e780a24dfc8a084e68e7b107c23745b3861e081a2a8c217005111be20080868577263c273401d93aa007456489ad05762ae423787ff14e913f62fd8a9a88df100423782bb1572174c3ef844b0892061c2fe85b310da1fec313920d158628e453383a91d7112562a3815d0262431a00ec01d081e0aec222844b25ce1c94266878315722a5455485cf0e06156456189031246125453a81c309fa27ba24ac2bb10022ae200ec4d5088a112c22492e727261c9436c84950f060074554451f8bf6147a24ac2bb092a2a842eb8a8c892b173c2e88a8888df070c4f741ed881e17cc2a8820900a207b4237866709cd111e55c82bb857629d42ca859f0896111c5578a83038e27bc4d6860102a215ec24a89108e630bfc10344df888a112405885df09bd1c6e0518e1e8ac7176c2b14719899e00a2388c2510882093a359ce630bc2478215dc2bb0b36071455486f913a90aee2ca86b3130a0aec4d0449591da1252359c9ef1536105c06d86b2892b111422380850929007626e801d0ab10aee30082bb24064a0237fc3eb073a216442446f9888a112c376c5db0256016478246eb91a6206c96e84368dbf210c6bf46db86360c62272c8f109c91b362f08445089604ac362c0590cf5158e222844b0ac51ace22384490c0646b40da46a39c12103c0e545638256156a15dc44b088e05442bd4221841e0eac212822105760b6a2afc55f0b4a158a34bc69701ba03645f4469798f2036c5de46658342437409f4643889e070231fc853021502662a181370636101c1d187ad06a6000436e80990c7e117c099463f86360e8c3d68215004918e612d83c706420a6c27b804b004918c618083d51bf5187e1ff80868277131c0da886510d223bc420881709be0414247851e809301248a4813a8c330bf425c457d81660964170888d039d15c617082591b16287c0e745699a721fec69e4553879e45ba2a7c54f025204b45c7454f96d204ac6544521866a07ae3c981ea8a3719943678028800f001c32144d9800e187a087c007021d029600380a481af001c06b44a5800e1dea231c0070af91186003857088bf001c2b44459800e154a228c0070a9d0b9e00382e686d7001c1b5444f800e146a0dec00703790d960038364889b001c26c443f800e12921eac00708c50e16003846083c3001c22f41df800e11620eec00708a1076e003844e8297001c22640cd800e0f52014c0070709009600380288043019c96b401b898e09ba009d393027d001e34b8013000e18e400d4007802614840ef81db004a001c010840d053203340e486b2804b052c01280130a4207746ec40258026148431f863103be00940f081db02961bac41c914f0dda45943d48d850e210336066899281a302d46da88128027004c182869701a20c0c009c013061210fc34b80d0887f0c2c009442f8816074a00dc42f156d004e34b89ab0026006c0e4830f01121864563401b8d2e2b1c21f89ab0036022430cc7fb158110fe18780128037004c220843f0d45004e1888697085e2adc0ee80130036076c35f814b0762186412846a38d46052a350c4530b951a5e00389aa819b269400380cc885f10bc539466983e63c6a321c4030a9d18f63b586cd0ed9187e07680eb005215a4850461b8d7e0c14304c253008a093203fc07f10bd16fe2ee84c70b6514fe36d8fb720ea25c4287c49320fd116e06a845a89ef0c048b544e7881e2b82270c011001a05aa140c3e70501136e3f385be8953000430f40f18bb603c2171c2e309c110ee1ff8ee287bf004431e420b883e082a0cfc3d1033d0ed61e684f686f312a443d436b818214fa1b2c94f09b50bce212837885730ed41794281882639d2137c5ff1bb9073e1fb8886837b0e9427341a7883e32120cfc3df0a1d0666191878082cb096c574411585c212ba010c40d004103be3f291c481a30d9453940cd90021bfc4d140c9872e0c540ad40218e0a48d2003c6ff0fca001c206802122da073c18486968043001c20686ff03b600840648643087210ec210841f1dd61be433480ef0112028c30d86ed019a034417484af13d90346012801b02ca33ec4f481150502292a066c421146d0326003840d0dfe077c0ed81990e0a0a8497386b2800f004c01080d101921a8400380cd034e1bfc704819983320222003c43b000d03be00d8021037a)))) (q (q (ReplayFast.packedGroup 6 0x166c178883506ee205409e8d5f1752176c62180af09ca21744208cc3025e0e7437f87dd06ca34d41d5852720d9139605785c5032e04a465d41a99ad6007436e8d23168605e46a48835102a0bc40d483bf077a2ea46618e0502520e7442e885b111622a43e5815b18861e0c89e41a985e22ea43858cc282f3348c00e86dd038a2d0c41a82f102f21394661915107ce0e740d44821881a1332385c5df0dfd1b7636e8d688c631c1418b870b0f2e18c236ec6dd003a2d0c410834506ee35545d48c43259e17ec2ea80af02be357a410c6dd1042074a413c22905a9208600e8b430be64b9c15386d91a462084411cc4305d635240bc8bf11aaa02cc70d4821803a2d0c6a48c4305d60fa405981dd1aaa4e8447c8845111e3cc4083827b1906035412b84290e5a385240fc0c1004920561f583e716dd20464208f30901f04b40be47cb81661b9413d46dd9ad204c60988d2280c30e8c0f7831b00c21b72098c8011ad5018603082151d66097409880248f331e643e5480d91de362a403c43f0ecd1f2e5fe82e518411ee6316895e8b5b0fdc12c85ac8c271ee430947c78f8e02cc0588b568f8f30c40578b948e471fec044452383de0d1a00ecd6d03060a8c5a1801d0a4605e46218bf105d6355427280db0f95148e62182eb038a167c5d48d35137202bc082c0851e2d007600e81830546041411f852b0e0e0c0479c44e597e225ec6aa4365882633c209dc7e723c9041600e8183085a0a8c08287fd1a9235ac2ee81cb06022fc46a481791686102c6aa80db0c06131c4bd886910ce210440b88510a461c741c9813b1a6a028c04284a725be10d409181808277355469a80db0c0604ea0bcc41717e1041600e818316860a8c0c786050852071439183011a9235545d485dd1c0a02c442e885b108223c442892d30db2139421a86bf0ece1db4395852d06ca34d466180850252041441f817889cb1f743e3401d83060a8c00e8c831686105417284e51aaa03745f8897b0f9721a442084a70f8f167c69a44e596860b940e28d5518862ea406e859f1019007600e818305461c8c64184e50e0e2d0c1728d5501ba2fc447388691082129c69a865386164822272cc83038a2d0c1728d55175203742cd859f1abe34d47829147094f0214084448389ca4c4200ec18316860a8c3918483003a1f1c42e888b100e352200ec2a30306129c3914005803a001227cc01d211d002e00e800a894f120c5a184a71a92194c5a184f9177231d45fe897b26f6362a27cc80f1685129e27c84a7038a1f2a407cd550ae2310a3e5cb570ae22e6a241c4831686352470280b110ba210464182e51e6235523dac25d08bd120e3da8c8301ea194c5a182e517e235543dc86030906021469a830b0a5a40f23dac1c517511c8e11f81828ca7105c20a8bb889f307145ca44a7838a2d7211fc7fd1ad5060e15187cb1a46167c27c82a3094e194c29581c716862ea411f8bf1188626e4057885d108234d46aa808503051b7e3da81668cb71db436c844d0cb508fe18383ff0e0e10ec12d876d047e0a6a253c653054613e40e38b4317520fe40c287df0dbe2fc46218c831372107406c825905c2215c45e91510626129c20f83a70e45203608180851a691b7e29581c707fe0c3438387690eda1a1c5f887390daa203414f86df10c91e3e186878489f30a8c5d4878f1686071c5f88d6b1aaa036c89f85e109f2310a3c7cba905462d0c0e380f501ee03e45f887b90f1e0ea4823880d10ca210c731817302ee40d47d680230b3e485a406cc8311ce35523c7c169206a053c67846539a92194c1518ba90f1e0c1c5a18eb110ae217447881c717e2203c8a890c510191e3e6a48b431d62215c8a881c70f1e2fc44088c428f1f3ac442e888b0f1d204622484a6901f35546c58c42901b33c44cd8d54900f310c3c7c1cf190511261ff8448894f33c4641841b094d194e3c78ba90546194c6a48d6b16863ac442e88f110ae454405885e10dc2201c5f885ab241a33c41d4843b0e2e033c971478f96862ea43298d4901621e3c5f848078dc2138a3fccdcf241a31823f9c129025632ea3f0c5d90f1a2062329c1c70545073e1708259039d0316058865280bf10a40c78707080a096c180894f00be26441da80c507aa2cb433847dd810a042a3e5c2a30392348a3dcc0d901b631d23c7cd6b1906352417485dd0dc20364083883b107a454447790291b9d0a8e1518d6888cb1c1c063846482cb0c040b242a39ada0a8c3c941fb8602096c2058429031e253c4c881fb07aa0b5c3388131165a0c742e191d08ef7113c05f42a39ad235b4151878e89bb0bfc26e42a38f7235b43bd81c305451f1e4dc8eb118610a8e5d4805d1986174c1518d548f7335b43bd878f0f721eee211861e8f73070c5a18c831752310c0d18d548f5b0c3425b477b8ef607423ccc2eb223d1e4e3ff8d228ef735a43bd87919ada1e3e3fd8d6a8ef707343c3877a8f13053c2dc4787884211ba3bdcd6d0ef62fc23c2c70724111dee64185fd0ba62d0c3b9c39f0c4d1dbe1e881ef22ca06841a347638ec24b9a3afc0e724fa082a37cc43f0c711b362f982688d6f2194433884711663cb22b1c6030ac51a9e35f8835041e0eac1268dc10c3647d437e82008cb73dac3f745638e3e038c47391ab21991586211808689fb0c3c1e044e787fa021a272c0110a95) (q (ReplayFast.packedGroup 6 0x1dcc22183d115d214bc75c86bf1102190c3b5863d08b21ce492887da8ee70ecc05046978bfa1dca329c7fb19f900be050802f075e19443b784b6805f02842cb802e8a6b1fec6b3402f8c1614d4017465186120282017c1c307fe0c2481b80f701ea182c01780850ca60ffc7c683b308860f443e59217011a01c434b90df2082194488346978d2e1fec67e839919991a5e34b8cfb1ee640e2329cfcf1f5219447ef402f81ee15a4017869720a119463a386968203036c63e40a18202028432986128bd3234c21b448186162c0a050c1010ca6209c30580a10bd202843288d190bf634b441381011a3e05845c583f908d505863838e5a8143164c3288d2d194e0fcc68c85fb1a3e02842358b8a8143182c0e88827020205945aa80c70e0e181c18590cb0902058405081c0904f0dd4413896491070c540948892904f194408088270a8a164c0fd8d450c16343468c84b10bf61834490918d219a1c7435f83b1061625fc8518882904f164c3288ca71a8a34346968d190bf6347c3c6812d0c1a248c481855f08ae132a321c7010c5618a418586690c85194608086510ca72ecc4b246518ca22592235c5d508d519463ff81010ca21c1c06386531c4e3332329c7ff0ca204040b28c8d1aba0f9c06e841505ca1c1c1ce8437119e210425386531a7919461ba87ff1aa217440808d5d1142151445c8bb11c0a02c442e884111e219449698c8d0db2253c41348b98bf617443ff81fb191a0b9406e860d124e2104253889c916f1e0c0ad48a18ffe22846a848b5825a183419b881b1259228e21b88d111ee1832450c7ff1aba17ec2c987ff199a0e742e88d67025a183449288510c8a22762cb8d3c82030404594889b90022d1a080c10106ee2236446888f90021ffc6ba4101911e0404410888c911f1ffc4008101104235d2080c101245a223c68c8d1f242a2e2c2fd815e911f040444692e70db21c943c1922d1a32347c68685fb0c1a248c47789030c9e132e2cb8d0282031ffc40086dd1ab6353c6ba81010f4612cc39286d9175e363c70241019002332c6ad85fb0ffe35d46a78d650dba04042658bae82030f9c2fd872525ce1e0c36c839d025a18344918925125a229c477885111a6056c9698181077a040421b488d9a561fec6964887971634b490a8488904f0f54413488599a6334422b8cce904f0c0412d84050536367c413876691071dac3b486a9087d16d62da8a2291030c2c79c487f8256351a439c5d30baa2e2242fcca102562d9a42cc04b249d21563828f7e90a7011c756481d83222072373c3970dcd0ac61588adb02522c4a422c11322820a8241fd133226241fc88985570cae1dc4290483b8da64682418c5f30f7e043a417cb3f166a115c59746db874a1b6a416c40b031a0f8c6f4825b0e71208e2fd8b3c8ff3174c2e78b3e8c871ce43b344b19a320374635434180020d02034d39500d212c488745b78852190a0efc39b073a32620b0c4af23321fe20aec6290f6102860b0815d0786057420581df027e02f40d585b70141207e12d82fd0f95010e021820888ff11fc10c869a902b04fc01280bd04111fe695b813e8a8f007c2a38fc4818303040f8829c8f97102c73c47c7817a207a3ccc70509ed1b762e786dc8ef30c84077470b8cd20f5237bc25b06020a6236ec5d11a8d1b265fa87fb17ed1a9e5a487fb168d1a8e14c829d0cba3e2a309cb290b931ffc5a445c586120eb40aa44398b8a182c21c45c5825e0074272c4230b8910e600781cc86ff0f54169434b8e4a07743ea872d0ed5003e00e812f208a003a07cc439075a4a0a007c12f039203e400e800f0be64d8c71182c3061e0dfa07cc01d041204bc00787250392100c07c8eb90696048c2728d69003a04bc20183071f1a4a3c5f88cc3106633c2257c019001a04fa07cc01d025e003c10480f903921c942f982690d920dfe2018f8d05060ecc35f810d049a3a343b584bf0b4103e6097830f001f003c00e812f039213942018b43050640dc1e080f90111003e00e812f001e2d0c0e4808905ba1394181820901462fc42578c82801f04bc00790450039003e09781c909ca00745a1800f083e022414180f9a51e2fc43fc91511242357c2e7860c801f03e4272801d0be6063409784030fca0a0c7119363000e1c241bb87250dee0dfc09f800f004609941f18779075207847c440f989ca03d45a18613025e072429980f901ee41421bfc01f02320dfa2e2c30900d513960e1812e85e30f543b4412f803a04bc17886a3003a1b7409784e505e1149e3b283050e71139629585e50c0a443438183450fe238241e285c90fca1c24967859f0f2e1f5c3e9876507aa139492d834f09e24bf412881c10742133c25544e58a1a142c267811325360d961d0825085e3139400e86dd025e2d0c178910d06ca44343cc82dd0f8e17946838c21170e34441fa85df1026217442d88f111524b4c36c826d0fe246243c18409194604a419e83990d4e3352178c6dd16860074097910d09ca033c2938b43003a44342cf8d490f8e2ea4702885d10820bc2293c7c71a0e30845c385271026217442087dd1a0214b418290128a4f1e646838c21170e319c68885df1c31139600e86dd025e44345a18d23038a208a1b2c2eb18850bc63ee8d3483531bdc0f0412f825e35aa0bcc39d025238ca097cb43003a1b740d48d2302f2) (ReplayFast.packedGroup 6 0x9f435382e908de1b243c2889d0e46157c0e18bae913b096427a839f10e31ba46ba4785989e157c626446f8ade313c3fd8c4c84fb0204473827d08de1e14438889d03862fda44ec0810ae2070c5f548718102239c13e846f0f0a2ec42b88b9c8f0b02043c28ae288df00bc36d8bb684fb0204473846f005e065431188a310ba222c44e827d0346073c6ae427d87ea09640c28b4915d62c7c3748423083221c413e82dd096e2c5a44ec02f032a188c4518843124618342bec5fb187511be20f802f113a11bc5d88b5b15c62d347bb857c913b00bc0ca862311462174420888b11e623f417081cf0fba227247ec3a90c162bac18c83c70a0923ce1d48afb176e3d4c18c80d5078e041c16e8f8c91cf00bc040841d11ce1e2458f856f1835239e017860b11ce1cf45ad856f15c5239e0d69196914712244098c4e8f331b643cc48839a9e1fec6a84871902602d479a427d87ee1ba43ef8813016a215c42e8e57117a222c13e47a18bf6132218fc67b1cc60c7c5f74545835a47e22a0c2030415039e073813c80b7016c3ee409f8f46151425983af03b61afc3df87da813b100c3f286070846063c2a088d50bd646243fa85cb0de2134c04e809f1ea64a0a3ccc78325c91e160e18aea8e47070c5d846db83862d6a355c043011919fe355876a8ce32bac1708bb68c471a3457180b515f50ba617082e9189916fe5718afb09ea2d1a071c10101c50186205806080cf1f7c2df400580ce001230cc30b0f090d361f8888286830d341a041838fd6060a2f4c88d2401103620687988abf1cec3914439805e10e227cc25b0c3108de1f78236800b1a0c002436b8cfe13e214ac29506d5127e2148670873f0fd431140a5880a0292144c601093d05362ea860c8143105463940918ffe3572040c0a101021ffc0488c8c8143028414487ff029a35445fb839f1ab9053640086db029a164c36e85fd0c1a2484491892d22a2210c46988e7082a354c7828b9d1c462ecc65c85e9187505366a7814d0f4220847bf8725189a1b640688bae829b17442fe84151aca11c42f9872525ce16e434b860d13121e0c36c814d124624944968ccb114e23bc481885111a60e741f3812d0c9e10dc2af833d03020b7c43846db97c62fd42e8859317de1b6c2e3860c8db71054491892d1086234c7828b4d1c462ecc5e28bb70bd30e741f3854c851317a41448d0c873f17442fe839f11cd0a262e885fd051218322f4c0a117b10a26490915111ce3462050c08101221ffc64680810ffe024420a8d511aba028462783e905be0a24666839d086e233c42088eb0c250a263ff8415065209ec309839b11d62d4c30e427b999a1b6c67e4091810209ec6398c7d0ba217ec2c98c810c1a248c42188ef1e0a2d8c05092e718060244585427b8102105413d8d410bf6164c6a386dd0c1a248c496884311a63c145cc80a11c4630dc59b8289196509ee040841512ca17cc05092e70db226242f48c3b167a32e41f4825905be02cc1ce8d9304f517a62e884150bf617a41f4825905be228c05980e111d5228e58b839d114517a620a8afb182a0b94306839d07ce17a449643b78c1a0edc4754471975e11c46b240819a32343405080810c2634b46358571185123ae05982e11e6102066868d190bf61744306892311de25940508b2925ce1b640408c2891cb04ac65048a58fbe1e341cc8315025a229241ec5d1107a2104477892709c616ac30646e1989a1b8462748e3a4a631aa413c04311c51d16100804f00960822021c04100851abe12692bf04a500be017913f0141009e12d8026855f000c41383dc81c72c2c57580e3167900be2c9802f0142182c74e402f8d5e00bc15780a1061a0ffc7c6928515d62d0458b83fb163d1abe05087bb055d19463288b0a82bb05743ed4651967a239c575447b88f61abc47242af8142182c15780f503861d2a157c60b11d6073430580a111d60c241ff81551d3a00bc0c7860708461d1415785410d4e0ddc32842af81ee182c09e82b10d4e0ddc2999067210640b43a382af160d23ae050802f0386158c1bb86a691d3213c4288903124a4a74306465187fe0c247c687e50bd6172c9b187f50d9e194407c456396162d1c59e8aeb0ac62cda472c7bf0d3519f617d867d0535238681990970556424246ec51904b6089410886f71e361f1c8a6843e9183053c45cc41b0b7122862fd90cc912712347d348818ba617446a84859a3fa3b3237cd03f1fa203ec80a421b86624bd2013c21b0df2009c1f1483184b6084433487c7229a0e82088c2ff04b60ffc08840bb800602ec413c6d91cd91be6191821d0df11f2e6a38cc10e262e9a3b9c5fb02bf17540af476f96ea32cc05880f116e90446088885905351d2e1ff83b306120552080c74b01b204023a5cbeb01ba2efa3a2c01f0022466415d465184ba134a017c0a107fe1944017860b0ee605522b4c60b0ad234ea29ac5351ac901b603b806d04a51d06314920a8c8706dc0e64537a1e214dc8968745226914de3a0874b225d11fe33684f0887701b4974402f8b2e028401786510be6043c392883125ce0ddc71182831766070c1ff860b0a6e1f5c3e9843b08860f443e5847f1ae23ad490f881488ff03dc23f808d04aa0b0c34a402f8b2e00ba22cc76b0c7a1ce2017c0a1005e0c3422c83af0ede1eb222cc5930c160284017830d07fe))) (q (ReplayFast.packedGroup 6 0x34823dac60b07fe070c282476f8ba217e4306892310861ed43e5847b0edd006e00d870525ce47e240ec12b1981006e02b860b00360a8c696844907c317445fb8cfd063f054445c405b8ba22fdc5d8815107c1006e02b928f0c161f7c02d82a3003611bc68c85d10c1a24848a888bf0c25006e205903700ae11240b4928f01c603d42e8860d1242248c8a8918d11822f4c5f58153098e006c709884b17b6167429c8bee80b74a3c45085d1063e0c0440e8b8b08de05442dc84c90836329c02d8cda903b112402e881d169a13245e2481d8ba20544040c60d0b72020420d8b80863f174418f846f18d6054420e85b8863f1744306844907fe24844919151108623045a6881d0f5a0ebc1e7831e918348349098500914317446918bf10892230467843e18b72132420e841b07c233f2440c3a31da120e61d191908fe7054c40745b18fe62dbc0968b9e83df0c6c1d181ef06a616c441c481d969a21245e247b5962e4b3457147318f6a159a359cca719b6054c1cc89151d9a18e2030c40b031a0c6c1d284271bd207f40308dd90fce1542331c5d10c1a24848c68d190962006c31cc59d1a05186e05992d3193d181e60f80b325a6343a2dfc3ab060a083c30d84d909721acc74944f7903e136427c40bda4ba430c09f4027804e04ec380843f07aa3a8a013c30104b6109c205818d09ee0a6c1da80bd004e0f8c16880ed0c711456201808688f704b4755445f853e0a741eb825d03e2117c1c640819246210c424808117890f866668c8d0e62313a193c75525cd06f60a980a582a22f4a035c5f90bf6355202dc1bd07c2029202bc05700b60c9c03587ff100235446a785f3081e18c439284cd131230dc3c186dd1a8e32cc1ce812d08f6145467180c9114e232c30e8b3688f70774396821d166e11ec69788e90c8901ae02b806b1a1914562098ce2864f2594035c06b00b6015c6a787fb208a3542035c05b0842015c305806b03862202035c05d19660c1c3058b990cc62f8c450802f019e2cdc6718c37015e0e641d98ec52031015e30585bf00d6245c2f487e5005e181c02d8429031e259439292e70be6103c3cf87a30f2e015c28a851b103a00b4193491780b6411448b40f18ba203c248bc06b0c16016c2df853303861a9c017857d01661c5c21480cf204a1b943748303005a0ecc25b8cf920320e6466448fd908623f248accdb1a3e203c6534911860a37ea035c05b0c16244403581dd0e5a1aa418293b30a5e1daa035c06b12c9244602d85bf00d6184c017809d12221744489c60d0bf602442a34911924624b447788d3005a16ac696890f99fa0e6c67945ab8ffe362c68c409d98521ffc627406b8b7e016c1838429013a01ac2d548fd924614422d5c02f0386188c02e85ab173a2ec45ba84c70f4a1e34479c593174d16ae2e8881310ba210c47889230c1a17442d585fb09c61ba46ae409d8b7e016c18381c3005e174457d8c3b16b6188c2fd815f1882027462792771142017442e885b1836305447888a925a61fb41a6480f8732203a016c1630059239e5ac91bd02be30fa174cb1916460ba458640f18c462d6c0788c408a8f17ec68c409d8fca181c0c785eb013a4d8c378854691430ea47c6889d878e0c62440d1ed010d20f61fe83ad09f516fe30585bf03a11e66614880118991e165c587ff176119fe182872d1a6d16fe02d9037080247e22bec60b0f0915be8f68f8c8adb083c128456395a202cc5a845618e5a19fa174c39905d113d6000802688df2f643ff8bf687f7048c8c840a5874a029204fd2eb013d0ba618a83ef1e9504562fe83fa82030354450409f9092204c60a40819242248c8a88843241a212464c405b822a31cc08a80810ba2016c141809f191632040178b0b18060b6405986e505de2d8c41e81070386040204fc08100b60a0c20185d1022a027c6408c5b16160b645b181c3177e17f41fd814318c909f664687fb1915016e08a8081191a0ba45b1827d0102045464682e916c61004585802f180602cc2fe805b18ca483443288ef1b1631f202dc5d11f1a0b7402d859718dd0ba608a802f18061ba448d8c7c84fb070c5df411584fa17440178c37010213d423781c305d2100c2e687f50dba2f8c08a80a30ada082227ac5d1166d11be2e883b78baa2e62174c88104f90b6605880f18256057c07885ab0b52217442d88f1120a138c3cc855c84fb00bc16c8c37166e09f4040825905c21a5c5f181c317324e5c1cf885b10861b64482892326c64b9430685eb0f0616a46a3887f0ab90b662b0808104fa158c2b783b7010209f42378561005e0ba4141856311ce096427a881307ea0e7c6b2885b08d61b6409589050b520b649724563850600bc6208697176e070c5ad86230afa057a2b0c46f005e02042df81c30ac511be040827d08de22742b78561076f070c1db8bea8ac3020413e889d0ac211bc473cb9d076f17ec1db456188de0b8412c81a3073e1b649b192e50bd61e0c4098843124618342d4885b120a15846a9489d810209f4237889d15c602040e192851147183449091510ca1227605a881310ba216c42188f1120a248c30685ab0b52138c36c936325ca17ac3c18b410ac304ac48b446f880600bc57d86970ac22eda13ec08104fa11bc5f1889d03862e6244ec27d166e00bc391cc3703463502237c697166d09f601780810c16) (q (ReplayFast.packedGroup 6 0x2004686428980ae006c6a480310512338c44182b917c6070c00d803100ae35241448ce311060a0c6a3840302a617e43058b9905ea32cc59b815f015e171461b42f587e20e6443b42b985061b7418f42898062006c02b8d4911060a0c6a382890e4a388c3c1847b19650a2600d803111060a0c6a380571a9217e43058b9910fe073459b815f09923aac0578cb30f060d0461b4031803600c414485d31aa24e4c36e428980360ae401885f3054e30dc20787f50f06015c6a48289038626249c98d0d1966351c1ce812d198a242c469881b00b6032463985bf19c50a2601882b90be6103c3fa878300ae006c6a48be30512343494089892726219465983e11a8d0a2600d803100ae0a246a442b9803635443ff8d0d00ae352401881c3051310045f1815111720a22018c01b076e00c400d80570ffe35245cc8d5107d60ae465988d502fa351c0788ce285730e74966812910b6210c1458851120a232c5f182d902a6338c15c8c3700b616fc63942b9862e21543c18cc51a8d00c68fc801b0062343400d8b9908461eb402e8b370e4631ca018c03100362e642fc84c919650a260a18ce282632c6c0578c168063006c02b8d488037015c00d8031100210b430581310bd20a242f9840f0e4a26242668783199611ec6b242898bf210b430585e9100217445d782751996235423842758bf213220fdc42719f5042e1ce83e7086d00c60fd80312726388c392878325ce1b642f982a70ba2015c00785f925c21744477890302164e84051820902464e3462080b3168107ee23c801a821732e46628d5282030e6c02dc3e9082a1532018c01b0ffe016c02b8d6d05122fdc2fc842d0ba2183449688d3020202740188c8d0b7e243c3094031803610b402b805b0ffe35b41448bf7020202741f485d10bf2183449688d3124e2104491890311122484486841505be096421b839d0736333467e80990c26359c059810b04ea05d443588db0ee200c2080c5d10ffe35b42fc860d1246240c17a8921115e46346ae82b9191a07ec21480270602096c6668cfd062a104c0a9837104060b4c168871d02010bd6205839d0736333467e81ef0132359a15cc4150ffe35742638d6d0ba217e4306892d11a62484457918d1122248c216835119fa054c30982e501ba10dc28f82b907760ee417a837286a310543ff8d5d1ada17442fc860d125a234c4938841085a184c172892f086e020c1f386bf07560c2c4bf8ccc85131744144405b8036015c3ff805b1ad90b661ce835080b710b402d878481e30e6c1b0405b87d617e421685d10c1a248c42182f70c25006e02b801b00b603c416c85f3081e1c940988989099a1e0c1aa42d98036016c44640f192ca016e02d81c300ae006c28a85d109ca0a0c24e82d90c4617e430680f112461b9442188ef2742204c5ce449d85060b645d785f90ba22d1c306849d11cd0b662e88ba916860b646af44e58a2a139402d451580b6070c00d85d100ae182c3c885f90c1a248c42185150ff60864409874b189d145600d80570f2217e45d782ff0ba2183449186a71086204c2be42ff8c161d2a174c12d16f5016e00d805700b647e42f9840f0e4a1e0c00782e9099a26241aa42e980ae016c00787250f06103c94785d10c1a248449191511206388c14182ff0ba2140420e903705d10f864818cc486ab347c23d8ca685ff2f146628bee85d332046628c5a810304a4312405b8c1617a402d84010d92015c3c881510ba216e420e903704f9016e02b8791251e182c2f485d10102183449188430432204c02d8c4c84332ebc3fd8bb0839f356c3fd8d5c81031b240a8860b0bd2174413383ff00b616e420e808105fe322a040c5b908223e3425b808080b71fec02d409f87fa1412030c15302a22f1a00dc5d100ae006c03081cf03864e7404f8e2306a9027e02b801b00c2073c0e1939d0ba2027c09783e10e4a4e4c3c182190c1a248c49288a710a21acc17443e18ba20d5604e86130c1a248c47785ab1a59027e02b801b00c2073c0e1939d0ba2003c04f92e70e4a4e4c36c8783043218341aa8923161a23bc30d43558f061744306892311de240c662860716450866603847b183d027e02b801b00c2073c0e1939d0ba2027465383ef0c2602cc3068923111216fc69686e9013d073e00d806106ea015c0078401251e086471181ce84330d540ee86290e8a1aa439283b3061e370408686930432010c463435580ae003c200928f039f1cf428a83e10ba21834490892322a222241d984fb11820d540e78bbe8a2b17445db831f18350d56575909f16150ce60968cea80c3006c8fc896500c2108c28a40618846015c00e84e70bf217440308bb115c62d6c306892311de362c5ce417d8f4612cc1d286fd0de2078429e40d383c21f6a04fcc6b11c64e1a030c5f90ba2027a00dc01b062e1e0c71c882117661dbc21c401b8036015c3da939d0f260d540698ca703f6018418586bf076237644bf80711cbe2512069c40b1a5a099c2e883f30c2618344918925114e23bc48188510e62347c2f6866319b6054c1cc83151d9a05f409181ab014634649d080d30fda20a419c47318f1a3312331c0270cc6184a013c301004d0d5602b801b0f6a4e745c588871086248c0a64027884e102c0c7825b004d0d06202818f084e0e9418d919114420d546f481fd0682078439847938f26) (ReplayFast.packedGroup 6 0x113c2c781b7035604842e185490b0e0b2415e80ad0c3613fc48840bf8c16074c1028329005e017405f85fb039d005600d8015065200bc0af81c3060a02b2048c0911a31057e30581d3002a0ca4181802e817f081410c85350d4e15f4057815e802b006c1d88205065200bc214860b07be02fc0618495033e005435f82111b1a094a0cfc7a70f360f5416b867f033d125621484b711190f7e194802f085212dc4b241338266113a00ac3df0ef600521fbc05d12c90b26214818f01d603b4164858c879f1f4c1ac42f1895a1a6a0fac1f51d09076633f840703b20b4416b872b07421ebc17342638a5215840a583f705e107de13182d683b30f5c0fb819e8283063c0ec40bf88521254061844f017e0aea06fc62d0c521f12017c619005e0aac04c80df040e0b743058543003615cc0e686250b661b24353841d0a0203642be851710d209643d988950a820ada06fc61901320aac017860b039a15cc305801b0b4a037c07a814102d2054418786bf0b4214a422c876b0d2623820a0c5a50ae6182c1fe814101be14120a0c01b0c162f4c1e78169075e0c3c35f86390fb630943cd85a10a52482430d84b50ce2050231cd2af0ed614a42d045a58a8615cc0b486388a2f054420e85170b4a1a5a31cc6c90d4e03640a881cf01ee03d404f90350ba60e7a312c31b075e07f420f83fd031a2d546f481e10ebd037e1d783fd01bd0f3e18687ad07a22ba40e642e38d860952017c02f0a860072017c3cf0c320aac01782ab0132164c02b8ad705c61fe42fe88a285c7015c56b86970ba6173c6b3402f805e189435385930afa073c17184b189621a5a312c20500ad188e36b8028879f0aac04c83ce8c371da43b586a902950f3e0178bb715d60b8402b8205079e2fac08380850ba3165c5ed43cf8b260f3a258c5d30b9e358a1e7c5d30b9e2fb2155cc5b0c32026415585d1177e0ff40a185d318ca185c8a889210961027e04f88be81bf037c1e780868c3302641ba45258a4a31aa04fc8630a21026604f8c5b0132027c2e8c01b040a09f22e2c8ff2731026604f809918b6006c56b85d1038617145848b61180217549cc88431246144463d45c5838617442e98b631616300c9cc8843124612c62888c7c8133027c04c8c6a8813085c1a4409f813e182c25884090b8a18261bb801a8c0f1f0c7c445c58d4e332c2af8ccc8963026404f8ca70f761022253cad70035111612686092061102604c809f194e070c65c8b17182a068c5ba41f783ee48121fbc529088902b644685ef0b89027e04f80ad00360814211860b03862b8c5d8855f096e0c3c5d74161973a041e06e86410a2102b600d80ad081217bc70485c4815b006c04c809f0c262e2c303801d1a5a174c2f88407111a34642588511124e21040b088e3015a129c31c8d1e815b14e468c84b11a5a174c28889271082248c4818889013a238c12c83f7094e041c05180ad0356048c755855b0fda1e2c4b1933b04ed181e69685d30c2600bc4718d19096214444938841094e132a099c1b70265139e38f8d18813f0264303801b09ce08140ca860b0c26027c35344e7840a068c2fd8619029a248c42184e71a5a30a438d84888c33182c4468e9d0af9181e04c860700350a8e17082a289cf108c2734607840a065430581cf013e34622f4c7a90681174621187ac8b93200466545c593122232292c7ff191913462fd8b9c873f357438f8d7485530d1400d42a384b20e7a13dcde903c106263ff8ccc8273144447d85248133200404c41378f5204dc0c4410182462d5204cc099085a006c3098205162d026608087ff085a182c04c85e90a86332a04cc42d0c16006c09c801b06be10b43058c8d04f6333417282a3074a0c6c1548923124e210c48188410132359c2e785391e0a1e1420385f11aba037479884a7014634f40d582150a52048c231855b09a2455a154c5f9085a3574288814d0b9e1e140a38d66813302643d48bb106824e6404e41018202226c15485c882031ffc0808ccb111e150e4c485ef0035040608082ab05523162155c01b040a3232080c101199a0aa600d842d0c1604e2080c415003608141548925125a21444698101085a33f41cd81530c3a3b3404e86191a7904062168439013a040467e42a980360aac10282e5085a33f41cd81530b8a17542e787851ace0aa42a180851d9a028c31f45c5840a14446ae42ab840a10b409785931ace173c2888090855334f42ce8d66835f061c0a786b7035e0aac15488b08293105c0a445bb8bc21bfa2a5c7b90a9516e61e387948b5701f40b3454d822e48e2150d1d9054105be014816f213914862f587f10ed21eac3ce83d48a3f0eec0144515909a16946b744e5a67249ca24fc39d22c6042a24ec40f0be623d43a24287850e4a0a22dc45b05a111c66d18cc6881b1ccc01c879703b61aa437886fd106a0ecc1878dc107420f8630a85f68777109410783ab03c2460a1dcc6b50e021db21dbcfe71b150c7e1278dff25790bce18f927a8223131c06e85ff113103e612d830d07fe1f9436682690e0a103418b8eb90b7604448a582f301f10dce5d981d2854313a41504361a29a127a18fc079063d0d568df881486a3096c2128778863f1a4494f82d481030e64040884885eb196429042b982a605445e4428980622dac0968b92806304a40958cac8037006c0188d4f0512))))) (q (q (q (ReplayFast.packedGroup 6 0x15c01683b303861b24200903704fa107435382e10c4e21a444a80d904b20adc10184e507de219444485fd0596020c04285690d8609440f182770e7e1674258402d80ae1a9c30582190baa4b3443089790a8a1b243a5857d012209f413a809d003a00b42c78315073246142c982ef04da14d43f08d74813b015c10c86a7259a2174420860b0e9615f405787dd0ad209d430c409180ae1a9c10c860b0e9615f40d181ce80bb31bc2cb8c8280af015c154805d12c901ae18285eb0a421fc429787ab0f3a1b041c2405d894e015e02b8091013e015c05f812d0036173c08385fb0a22132449089250f0a45444288165060a1afc04e83ef00ba482429482630de61dac1dd81b1062a0e6430b880f092a0604237814502a6078c0418429003a093c1678f4280bb04b4309805d0c8a02141ca839902f606c40a2820f1d2601b43574057813e041c3059037080207342df80570b2e007403591ff02c2183449189251086214496687f31701058613a8ba680af041c81b84010c1607342df861b07ca027c0b0805703c60acc5c084d1062a0e6424a42b389920acc2fd80851a61015e04f8107206e10041e483070c1607341d985bf02c204b419486bf0b42015c26a813d07ca108439d810d049a020c77b808d253e00ac02382b317020e64835906f20d219dc24692248567132425185fb0732339a0b0cd530f422e9a099c3a91f1a22742b7409f827204cc08380910b3a017430980850bf211cc04f846f0b7e06c41cc815302c214540bf41b199b61ffc67e409f82a2027c06d84730b4e06c2099c1330a76041a0b0c8590c4904ce23c813308720bfc1ae41338266184c3c28873013a4e644218923122504ce09981398b260072099c107026609d409c859d172104e62fc8bb10ba6183449388ed124625bc490890d115e46345ce809f169a11cc24c869d02721c74395872d0a3a11842d785790af61ecc0a987db07522e0209ccb5b07de0c1c3b386d90fde1e0c1d985bf09821f6c5c082030f660e64159413384ea2b8a083c13302c210e408385251766215418b878319021ab45b1410782c218242f8810705ca10541ef410782c218240b084390266041c05f847b0f1a34b2083c1610266006c38384390be20e5c232809100ba021406e8d2d0ba6041c09c82dd0e3a37ea1cbc161087204cc1aec2750f09058609981610a4a0d741548b6286bb17c41ae924d026605842928c030baa4e5c42d88431152232c00d839d021604a421e83bd116d087e1cb821e86bb05840998c6a82c304cc0b0835d055202721aec16106ba0aa420a85f105c20f7e099810b119e234442088f707be02fc2e7891287bf167402e808502120374048435d82c20aa409985f105c234b42e983df017e1e3468c81330be20d7423d861900b90f7e69685d30b3a017468c835d810a041a0b0c9650267006c56b816108020d740998143010e070c2088bbf191a31942e9878886bb05841868ae907a2187a099c16115ae17c40e18133176e313c2e986968267058420085f115ae0c3c0a183b303860b841ae801d0b2e04cc07a80e320760e645e98cdd010a0b2a1aec5f105c20584200830f02860ecc0e1857302d203d4071903b205e0e64052416186ba2d8c8fc8ad702c200741ae843908460ecc04383c706322e0420c8bb116b6174c12c83df11e50d768fc8ad702c2007421c84230be24b3442d885106ba0ecc0438597078e31bc18c8c65025218e21aed2cd10b6214442e884108460c3c1d980870b2e0f1c18c812906ba306c6168639873219121aec2e1015e1f7431c416184ea2d8c305874b04ea17c456b8bb116b60b8418781611722482436c835d0b3a2e9a0b0c5d3010a058231fd25b09e118e60d182a30db2482469846258bf218322f8c01b0be2182c1a28ad703a517c630985f10386186e41184c915c517c63289151124217c230cc597003917c6411860d0ba62d222e3c30f1bf5171682990330aee4132272c62701b2107427245c38612069a16bc13105ad16ce180917482bb49ec859863502b9087e1f3821e8b4b045467d458f8ca633ea2c6cc990c2e2f122a3c5470c19161e66587fb1999158e1e392ac871b0e341c783c7042e11422b0c54111c906260c48ca68a8304a40968b848103054c04045178b9e1882282c0ad194d13fe635841919b50a868a182a089bb176c77343bb8c5a0eea206d10d08190d462ec8730857b105c15e40f995ae03e20c8c19106a112d61558c56892b173c45a4463859a20c21fbc66502790f7e1f988a485eb173c47442e7881623720f5c65903d500ee01d82f485af158c5bc42c98dc6354215ec41d18d506a62f787c90e1206a43f842059fee0cd481341d9842e052a0d5d08104da419a0cfc41516c506763708c3682bf44042bb910a826717f42e34131816204c2075c973041102fe68f87ff1acd00be1fa8f350339005600a8329005e182c41e81d080bf45143974015865200bc00a80bf00be006a05fc015065200bc00d84dd0159017668187ff1a79005600d801511aa0ca401780bf00ba184c04e80910bf6057c3c280c302660c14075415f8b8a0532075c0bf002a1ea4194802f085203ac1d8867f05ce18ec0ec40eb865200bc1fb80bf817e0ca40178303015902fe194802f085212dc056401580360ca4017801501da03ac21480bf080e17c406181c308c6) (ReplayFast.packedGroup 6 0xf6e0a88153179d0d4e295876c80030f6c00083528a2302b40d140898d320e640a7841b062a068c906886710a222cc1b882031d9a05fc04181cf0be602b404486c1061e1274127450587320c543c6905489ef0bbc1cc82a889eb1984333876c89770f1c76044318976011c9884007800e10c2274c007217113960038a5c89b3001c5ff44d1800e2eea265c007190d13260038d3e8983001c59944bd800e2012259c007100512c60038c62894f001c5bf44a3800e325a24cc00719c112560038cd6890b001c67b447b800e350a23cc00719d111c60038d1a88df001c63f446b800e3582234c00717bd11960038bcc88a3001c6924439800e34221f7c007181d0f7e0038cbc87bb001c65243bd800e30621ddc007188d0e5e0038bb4871b001c61c4377800e30ca1bac00718450d760038c3c8647001c5d64307800e2e5a180c00716e10bfe0038ba085eb001c56e42ef800e339216fc0071a250b3e0038c708597001c5af42b7800e31da159c00718d10aae0038be68553001c65a42a7800e349a151c0071a9908ce0038c8880af0fd4119400385fa000c8bd806d054e0a8c1e384f90b4601d41d584d900ad0a9e8bd800305fa01b40f8917105390a6e83a8291a0fe123483c4057841e49a4212805723cd01b617e800307ba096c8bd84f9041e109428c872b002a0f5413b8323027620b41ff806d107609dc0db81d3037e16e430884a480db109417e800307ba096c8bd801507aa04ec1ff851904ee0c8c41681ca8097166427440158e021ae2001c00309ee0eac17e84f9249201d403687cd0979000e107800305220bf427c8f6f0756092a001c4f9012e0bf412d82a700060a6c02580ca80071b64380800300290a9e17e917b09f2083c12d80970cda452c9278e3701ae07c4242865d049d0a8e12d91b522d50a3632e848484fb11a48a180471f3d09de3f387e90051043e2f2810e84eb0f149594263800e35ca115c00717e508760038c488433001c23841b1836203a600380e8839f001c69c41b1800e2c9457b82df1609068e0038b44831317cc044c0070111059e6948c270dca342a0aed27b0d1605720b1c5dd10ca21a44b7881710323d6c8664089854e02220b0c007198d022e003808a829b1ff45fa41158616201a080c2e5082a26d436840d3800e022458240ad800e022204fc22b24c102660038d5680af1f0c700402d889e0b4200dcae5071d005612d842502760f54180825b084a04ec2d9821d09ea10fc14d4007800e027c00a888d0036388c2e48ca68037001c00a809f111a006c400889b0b922ebc05684b30baa0fac6a786d905ee02c442e88f125a6356a00dc007002a027c282801a802b005408082a9022a006c01680070202015c04c8631029a02bc96780d30ee6330202bc16100ad00b60808543005905860d6809f06e905360038c14822b001c5ba4101813e001c00a8188813f005404f810100ae001c20190370131040604f8403206e027c141802d000e0aac66085cf0d2d027e04f80070b0d027e00a8007013e015c21181010c3e3052080c007013e015c069802d03862dd42ea88fd2731034e0038cb8813f00b4003801b035a17f404f8c15089210e43c7858d02a232ac4339151010a2144490814d02f604045ba409f835a00b4003860b013e0aac183856f0b1a219442193990a762dd204fc267005a0b8412c8627083a036427288690e3a225415b820301230c3c1d986bf088a171a02bc007178900b658b8007800e015c01687990c122232016c057000e223400d802d10022ca404f8b8b081e1c9426684510f06347c23d812d025e0bd404880bf19b60e6432284ca817f0eac0b18606813f00b400388010baa4b3442189230a8d00b602b8007111a0fbc04f802d081e1c942668783017e173c09680d305d6041c49685111ab5041e1ce86ea81a7015c0038d2a8123001c1ba405d8756034a016c60b03a6001e016805d000e006c1bb81c3176e00b4141800700360ddc62085cf0652017424e8afb0806045481b81610d2e2fe2003c02d00ba1c943c182830652099c24e80910036070c0b0800717a62fbc1cc812d08f60bd400786450ba1001e016805d0652099c24e801b02c2001c3588403206e0ecc0488283020e059c2e781150d2e31920b3c2ef030e32046768627083a139418a839910ca1d0c7878baa820f00b402e832904ce127400d816100ae16940834161800e1ac41d981c3083e1f0410b838d236e1c4403783210086485c2cb8166820f00b414180bf80ae3592048c32900ba00b4133849d0e4a1e0c1418403168204b400d80070766070c81b86b115d6045458f8b0b083e1f0410b841d0121027e02b8b468123145c1c682511686165c03786aa80bb182c3a5805d16b600b4141860b0e9601746208403003617bc3fa878307e20a342d4846a80bb00b4201801b0bde1fd43c187f70db2001c141809d01220ecc81b809f0a8a01745a6842308f60bd45d487bf0b2e2e443228085073205ec5c081450719017601682830122100c81b801b0fee1b6404f85ef0fea1e0c30583b302aa0b74057939905461ab442e805d10821f7204fcba70546320204ec129025a2e9a048c02d0506100c1948b4115c625dc158801b259a17bc42d87f5120a1e0c2ae85a9099100b602b86a7003600b40e186c90bfa02442be8b550b86048c419858e8123)) (q (ReplayFast.packedGroup 6 0x213c42888ef120623340628b830c9e2e12062c19f0c39028606283eb10ee028409482d91156056a050c0d1195900c606780ef030a03141f5839d01a2302c01880a118aa02bc6ea80ca81a30fac0828c5301a23022062c301193a32840628c9a86031ab41f88cff020a34120c2cb8b073a2dd2077c0ef15a60e7456740ef830a0e740778b0e830b2c8c3568b0c81df0e7457e80d115dd03ae5c88b2115e62cac0688b008157033c7f98fb120de41a424980aa817f13f40e881d302fa0be438280eb03ba1aa49c9849d0dfa1bc40f08035075602fc10b80ef04a206142d042f9806a0be497385e50b8e074a17cd2e726c6074c01a86bf0c2a1d92148c6a90d6a00d421e8e090f2e0f2431140358fd61cec01a805305221aa43ac81dd05f10a4601a82910fd61cec01a80530eaa0f04382817d03a617cc207849d01d60774572869301dd0a4697383170e421db2003c00707460c020fbc3ab02d100d601a87510fa647d201ac3270b36167c21e91f523b21d5437886fd106a1c9409e8039062e1654886805d006a0bcc0fb80690c6e0cf409780cf02a60a443e885170aee41e481082d7056107de2cf832723ea1d5418b8595006a1bf41ea872d0de201742f287f507960f241e2859b087a20d4392813d007244343f2854f19ba0dcc0fb82d107123dbc1a741f789da084482b8169130205ac30281f7094a45a201ac32723ea1bf4378805d0b36167c21e91d90eaa20d4392813d00720c5c2ca910d069a0db4034854f06e600d41c4c24f2062138482b437399ba054c097436d8dde3f0c127800d20610d966288b65180a32440688c8e869b0c9c8fa86fd0de201741a6434f825e02ac31b81531fd90d362cf843b0b2a179419387f5078a00e4392863722aa072a19ed0ab214a123485443278b36167c18b8595221a20d42f2879f0f2e1f243eb895d067a0c9c3aa813d23120f1c1e2834d069e08b4913838b0c6e0a421a7c0690b0a0d3a1a6c5e50eaa44341a6858525360d3e39b8467009a14343698364869b17943aa9189064e44341a691450a160e841a7925b09e209421a6c54f027a443405580cf1fed0cf618b87970f3e1f5c88688350c7a1db41d08444862f1fac39d83170677185402943178c2a0c5a055c0ab09410c5e3a992e70eb60be61e081d285e34b9c97291f503a50ace3fe8cca84e3044c95c42698f3e47d20fbc4d30da607da0c4c41319b9042e94991e881b30fc41c440d581b2134406e82aa81930e5c17084d080a7068c131805301aa062413482a704da13a4242810b119e210446588a70e4a1e0c064812306da0822136c08b02c109a602981d28313098c02981d30312092e15382eb043903561318053015a0dcc06a419b8132037411940d584c6014c06a4185845a0bc2074c2df01ba0aca06ac0ad03a603540c280e90cfe07720c2c08b090a103c10e8161054e133439283e9062a13a42358783025a127a07cc68d016a0dda075c40f099a0d1425780ea81df092c126804308a9014e029826281970614057825905f1014e029806b8116068a029c0ad00d6014c06586cd0645032e13485cd062e1e0c0b08089a2fe0d32029c0ad00d61b34201830d02aa0e5413485cd04e20c5c3c18ad7055e03e43828089034610b423284990946129c23c84b108461c4c058812907e2435c42e885b0626210447888a901de0cf412e81e3053a032c177802b1e624b4c02984bd118a21d2098c6db072d034e05a80b3038611a2035c06b011208ac0e1832280d702b456b8195019e068c201819b0932128c1de81310e26177c09483f110ba216c42088f111520bbc96988eb0db2034c25892e502aa01ac3c18395027a0cf41368ff08337065405681a315ae066c1f783770e261a342ef885d10b623c4454834d0f064b9436c92d30719066e0d1816107ea02b456b8195016a033c201842d062a0e64094819710ba216c47888a906761e0c0cd92e50fea17342f5813d1fe611047f882e1097a25f44a482a30db24b4c3938ffd25f23fda044c46d04c606b40e684850346022c044816081b3036406d82b685eb0ecc17a81cc8983219443388b306e2240442344058836061c45e825711bd02b60568b46858b0f5c16242a5854a034c21283a7080a0f1c22144058c860e9c3394291852215521b0c15102a62f2a15cc4050572337a183c4290816207c1b0843e85eb100427d40b5860e130405a82f4860f02cc05783068157099c28e80ab015e2e32292cb4716521ff45a445218ac215045b3428b999604a4145451d8d1a02aa28bd1292266123488d44eba1fa44042478fd285230b2414884e7a0ea05cc8524291891a0a440b990a8882b0a9c20a823287bf102c275410585ee02c408243a382560f7a031c3a300c512b625690c0877f0efc69542fb8ad61532025c04b05f510262c191ce880b0ae40a78bdc877f139c635417987d605e2145cccb025a2e8a071c3a30636109c0c78405068237a40fe879b03c210242c84013906a004a070c39d025a0a2a069c303061e034c18181c7177e038c18180e1191907e648184dc81c30c0c58583030a2e0b7407081c916c5038639986d907ea02bc63e8e1b03f20efc07040e381c6145e18483031805038e0e3830305ba072458580e322ba2d8a28ac62915690b26855910302e641fa02fd1a700bd06760ce85150dca0b2228ac8711a9d) (q (ReplayFast.packedGroup 6 0x1d0c89a423f9ada08fc69142658046496c36f4261890e01a211bc75522f1001636380048447076c88c421589161a9202dc49700b5082624d805a83f3124c02d41ef8922016a0eec48f00b5076e246805a839f11d402d410787ce041a0dfc3f11ddd02ae18d80aa821719e408541af8ea20a3200ac30b0029067e96084fe80030f3400041978cc210c20c4c83500d5061620c81ae82fb109c22f417987ce127a0adc40b08c5056613b84a482ab2d1c58687fd1629051e2ec85e105fd04de09793630039040e0818b46810b021402d41058e2a18ec36786a082072cf438f8b0a820313ac02d40fd813a2dd2078c53f00b503ae333922681c311cc02d40cb884a0b4c16a826108ba0b1203fc195074e0c341ff815480ab0a9425c404f85c2040a004c267032a022c09481d3061e1cec0e6842307e2065c430897900620ecc35f808700120f1c31f804f00a616fc10a84cb26360df2027c1950bc20152004c6bf032a022c094805b010a074c1d9830f04aa094c2c2804f0b8e01fc00480cf01c1013e2c282c32062013c06540558c7e01542228071044e4c6c11b40558c7e015411b8ffb0fda01149c48ffe80ab3b2498d40098252022c042800903a603c4340805515ae073446c813d01c203f405780eb071a0eec0df8f3d0aca215c262918d04de04e2078cfb51f6612347dc40eb9f56224c7d240e19f363e742468fa081a304a40958c0c817f0f5c192837e81570e9495c4069898601a402d40a188ae016a040c5810b5215fa036c0b11bbd016e02d8595039d019e383835280b7073c69a805b172202040338cab028e07145988cdd03922f6c20d8a351a0645441cd88c9026e01b2033c1cf00b62e44050805b172202049c98d3d07e634d40558d03073a4a0420b91510ffa232469d8b31020201b4637806702ca34ba040c05b172234d40e78d330156340c0408cab01c20282040cd3500b62e4469980811a7a02ac68183ed0bb24d3429c81cf0bce101c05f831b074a07145ed87fd030e18049408d3b10ca240c4b7884b098a0344091925f06ae044c3c187ef0ab21b6426b8d2f0a56141a068c41702a23c943d986210f0614f205fc0811a7a073c0508cdd0736054c0c483ed2502052443391510ffa0b7442888c91a762cc40bf806d01060ec495240ab80b62e440e481ce8103073c0e2883517b632ac07080aa80b734d40e780bf1a7a00c42f288351a7632ac1f880d11a66176c78086ad0102216c421878319ba21444658039227a1fd46818c2d078e0e7416c805b028a168c63740d1839e20d465583f102520a0c8bb8f7f1a0630b436c82ed166202bc0cb84df02f102fe69a80eb1a06034405f8caa81df04ac7af8f00817f073c0e38bdb017e2cc2068c1cf1e7a215c8a881c717b6034459840eb9a6a073c59880eb19563cf442d890506a2166c69940eb8ffa34ec1fc80eb1a663c0442b885b22a2241494084dd17b61e0c3f680f119ba0d046168dbd0b7e31ba075c59b039d034645f8d30817f054430081cf107a31bc3688865108602fc69e803911aa1e0c0fc8d32817f20f4637841d075a26e456f8c2d02460c2429140ab8392340a050c1c517b501b630e8c2c80cf1ff420b818709aa0fb43f587df003a18040a8850110ca21b44818b310142040469d8c6f00da34c466e822300ce16f46998575026e056465540a1881617741cd839d19ba32ac0a381ef1a65027e93d86350c66005a01ac46723b209a2018c7eb0e760284029840d0fd61cec0508053006a166c01840358fd61cec050859f00a500c63f5873b0142014c41a809f015610f405f82890562153c042910d0d1a033c01886151f3d00c63f5873b0142014c018803504860f8205fc7eb0e7602840298835013e04f401a85e501561fd41f291f50dfa10f401886bf072a167c2ca8467017e18543b582431f6e143c83a40cb9fea3fe42498f96817f2e441b988771a6502ae3eb8030802f46e400b80190e1d027e01887eb0e760284029910d106a0d149738725093a07740e2939303921bc43cb87d5013e19fc10980ab060a0d2a055c52d0ec60c7a04fc40f031a1f9404f403180621fac39d80a1067500c601a86bf0eca1fac39d80a100a617dc182840d0196166c01881cb0de21fac39d80a100a6443441a87e5031a103c3928797013f10ac05582090706099404f40aba4760a1a018c0cb017e1fac39d80a100a6166c2cf80350d7e1d9436c8595081a04bc2fb8305221a20d40e2813d006202ac31b906d01a2054c84d40d186ca04a4174403181a200c466e83990736326a068c0d1073a1502068c3650736217a018c12f01d60214067813d05ba0a6c37780d10f061f2401880ef0c6e138427940ef81de08e4082836505ae0cac7f7410582a60d8c82d40ef9f763e5c7d7836905ad03ae09e80eb01de0ac43c1829b01a31dd43ed40ab827a02ac158854f010a3f4a065c0350e060a443b240bf8fd61cec05080530b36167c01a846723b2197c8fa401b8b72006a050c0bf05f21bf437881e10e0a05f401a80a1093a077435483ab042e1a6c128859f104d028605f80a1081a072a050c6bf07560282062c2bf0381028605f82f90e061c140e2817d0b3604f421381c70dfa1bc40f086d90fb6167c2ca87830f2e04bc0ed85bf042e46dc1c784450626051416e876100620284158906c814302845ad8b911d9a) (ReplayFast.packedGroup 6 0x68c18780b5019e00b2048c5bf0add022632e806880db120c9d8402d805a108c25b806d01121afc30f90152026025480781f903b63e6480883790b261bbc048409587661afc2c2810d049a011c9804089805a108c25b859d00db070c17480071fe100b617a802c80ab0094297402d81aa18ba012c52d00d600c429685290346009402a802d06ea10e416f83dd08a202cc26381cd0f4900b6294852d03460094016805da462015c018816d043a08ac151809902c215c46c5839d046623e42df88d309d210da02bc03104c501561878055034e015a02ac30f0d8200b429681a300ba015c0e180f501aa0ecc02a84bf1f45015e29680250a5200b436080cf061e068c07c80572029017629681a3061e022c294873b00a600b4012878701f2033c13683b3201a13dc1cc8499077a1ba40da8d8a804b009402e84210c3d017601287bb004a14b401681a30616035436080f5207e015e216873b042a24e48c584b280ab40ec041817502ee094c817919d20550096360852d00ba0224012805500ae207c0e9405784b610a42278519229a045421f870a804b12fc29682a70a5a1cec02b805307da13940448f29233201743f5830b0d8200b40d18485004a2be4127821902c2078c2dd83150646034c10f82810146232c3c688a708d60cdc2f68134804b0c2c36084ed00ee0dec3b391a3004a0f0c3808635012e459414c822500d9022602e852d0e76015c029830b0d8200b40d1808900d612fc05f80bb019602541278203033e0a9c1f6843701a608cc04c88c9014603744488e0c812b015c02e8089097e14b401686c10a52068c05d873b00a601ac065830b03a2067c0f881e3017e035c37c8215126e461c06d86d9054e0fb421b8161090a0a8c119809911960a042ee80dd11de1e347d180952255036e0d187670e3a09d414f825704ba0aec09782a30466044404c40d7833e02fc0d180a3054e034e1f684370466026440888ce819714b4185825b01964cd416840cb8a5a4cd417340bb834601ac05f830b04a6095405d8c3505861d9c395815a817f086424a839907b902ee0d180bb092a03a41ee8399207502ee10c819b2075022629681d280bb14b421740578a5a10bc018805500ba14a402b8c450756015402e87530a52015c18586c1076a0abc0dd80e300da078436a8381097e094a036c7db0b3a1ec202ec427061614a415786c10ece1bd438087050756017425f859d05c646cc2544057861645ec12d800309f21d4c0c880ed01ad015629681d0805b14b40d1852905ba02ec016806d0d821d9c02a86f50e0211241d584bf05c605bc14282931de604ea02ac52d043a1b04036802d0a5214b402b805503a1015e16e87670db2068c02b85bf0361015e17082dd017e09b404482b7059e04a416c8056817f0e9c10780ca81270a7c12f83ab03c205f2036c52d034601b4176852d00da068c36082eb028600b416e8767043a096c918822b08521464183406d8a5a050c39d8053005a068c29480bf03e601b41778499098e034c2588093247a0ef2069c52d00da0bbc0a180bf0386119430181a301b601ac2518529093207cc39d805305ba373c360816280db14b4035816103e6050c05f81c3032a14b439d80530fbe00b429481a305ba0fcc18a839900da0aa40c28421029e11a409884c701a61e920a7c187029e266c20d84c0830b1f7c064899b030a2194167880d09b10aa605f852d07320c5439d805307e614b40a181c3005a024c39d80530fbe08cc0c2822a81271004210809305ce13ea036c5290a5a0e6418a873b00a60fcc0f98143017e070c03587df005a0b7426482ab00da0adc2ee8421080a25b440c88090db212041c641f383e614b4035816083e714b439d80530f1a167423541cd8f1a167423841438a5a074c0a18423039a0b741ff8fc8839b14a429681a3028606b4136873b00a630bc07c82a30132073447c8861091204c437481b4839b131c01682dd09c61b6458141b591f223c4430897509121f842ce82fe828714b40e6406d8fbe0bbc15484f7062a0fcc0c2405585ba15ba016c52d0a52068c02a806d01aa00b43ab875305ba00c42b783b3039a1004221822b08221c740d18699036a21a440b8143043a0b8416790cd056d050e03583b303760b7419f81f30b2e1674957916080db0154016852d05e9015601685290a5a068c02a806d02860874170823282870b748624089838606b416582e1026101b60e181a30e76014c617826d011201b40d182cf05c21d2c1bb406d834601b4191408983460adc170874b071901b60948e6310ba23c403687ed0112121202ac52d0e760154029872b0e5a00b40e184230ea614a40d182dd096e09b41f9874b0766033c07c814309ee0e6424c84a7077a0edc17b4143884612dc0e1901b0fda407423082e9000e3fca060c7ed00d9015601681c30a5a0b740a183c900a902fe29682a6805b14b401681a305da0a9a016c52d03a214b429481a30ea60b740e9802d0182092a016c1a303a610a439582dd0176092c1da825b08160f8c8b5866902b602fc01642ed85ca08ca174c1c300d604f216ccfe700d90b5e197908485a701a42cd9310858b1e0401442bfa23644a40ee8fe280cf1dac3b6806712ba476403442a58082011425d429b87221bbc1c7429180420dbc981428d83422c9a143c00d262109be042810884d3)))) (q (q (ReplayFast.packedGroup 6 0x6c0278013000e096c021859f0b2a166c20585e7018e17d428483f70df617041798119019a01a2009c00704b6013c021859b095e0714009859502d20054097859f05fa006c00b840b00ba01a435f805480bb001c4b8848700ce1d04991916a809f001c0e280130b2a05a400a812f0b3e166c17e801b002e013c3ec806700ab1494029808502a23f02027c0070b2a05a43444043800e167c2cd840b009e014406388448037001c2cf800705fa207c00b8013002a102c12d81c5257a023490b82d5003201cc0218b550cfa006c30a80550fa21f5c11e8595013604bc02e806b007e20fa035d0a7223a15dc888405d80ba429488780e106c101760ed91292152052486a836f02a22f0202bd0a52152076c8554055800e102c30a92df052a1db42ca812f00aa014c0a882c909ce076c854405580a6054484d4043800e006440f859b027d006e12081af1e35005e00d8017000e043c3489393038a11f440f835500d5005e003801b021e18cc22593930fca179c0c685950c1e005a016c615000d006e003844b272607b4973913d221a102c2f38ae50b3e1f4c29880690086023400c84af052a4b7a009c00704b60714212802d08964e4c08781ed0026010c6ff82db0d0e1a4430a80688027001c016810f0f824e4c9738191084a102c12d85e70026205496f828f05a201d400d402d805a2d540014053822a2f62027c0070b36167c150402d903e00b2017c0070c2a1f342cf8260805b0eac003818d084a102c001870d0b3601fa00ac1c9000d003e8c9806880131ef48c140078346024c04882f5001e022c2888031000e132c2688015056e015c25a40078a22024c1878007005a144439d8053001e0024045826d005e0e5c02b838c805f00b4049826d07320c5420c85110e76014c02a830f04b23d3c19181c301ea03541d9903a805b144439d8053012601540078009061e0ef423282ef04b2070c06e8323005a1784057804f005e3d5c0424055801e002404580c900ba09b2007c00f04661074288873b00a61f7c0c380090116121434c821d02c216b46e7400f835a1444049830f0add0026004851101260c3c003c0070add002628880930e960c3c1ff808707a22ba421190370d7e0ecc39d80530fd6022c07a80d500aa0ee431e84590ed618d434786910012003c0b485c481270744048c26d01160176288873b000e014c242809900af01744268091064614440e1805706be02fc018859d014604e202ec3150a22024419181c300ae463445782a700ba08cc17280dd043e233c420859d04dd01761af81c3054e13a405f8511006210a41828093003a17fc0a98371040602b415184c700ba096c22d85b280bb0a9c02e8510815b1444018801d00ae16740b2808501c20bcc12590950c6e3f32049c5110386164c02b405d84960172048c19504da04a42f08f3d062a0e6406c81bf10b62144048809303a609b41cc81290a2202b42948106815b09b41cc8195017a02b4057821c817b22ec1d9821a815b0ecc80c409384da3cf442e88f1062a0e6409480d901820a8a048c1950e96466a02ac0550a6501ae17e8d36804f14e43764025964e4c6a00ac4d1000e12c2004c75d1e19001e00380150506098c00a800908921442004c027002a070c191821d004a02b403581a302c208cc4dc82e110c225e400440258abe068a004c1a3015e0c3c1fc85e1075200b400486bd004a196a013c5bf0a21005628885bf002a08740d18415054e01ac048861d119e21040d8800704661674042810901ba026200ac1a30a22009c0e987070816031c18580150125009e15380070bd2144402a81d3004e0eac18582ed0122437a03fc13f00fe02f2048c39d02c101fe190827a800f14440bc81810646051c0358007027a015c731885d10b62184445890512f2068c187842d07f20ea42248133030609b41a8835d00fe1fbc40486d908f648242d0407f815e09b418787ed00fe09e4198906280ff0c3c136807f0f1a0d74170809108dd06060e1805682f3015c27e8262820f02140c0405780d60584153805708d60744096878d02f2068c2df83ab082a0bb40c281070626242c18c8351025d05e6242873b00a60a9c0c584e908d60c541f981a30bb21b9c3c68323060a1afc096850502f21b64125876d02ca01520c5c48509d2068c18a818585da11ac3c6812d02f102d637780b4802f005c31a927a82ff445489681db224504ee09d8fde82db437c87e9101048e05b20acc1591f8d053e0a790e882fb3f747f08fdf0fda0e7a0b7c09b01d20434394810082db07747e941638046485a0adc683052105360a6911482b3434c0ee90d4827704ec88b414f9f9e0774876414da24607747ee40a382a6028a0a4d079066a449a0a1d0fd1fa607e4881413b83ba4492044c59f0a1622b428a87b9099e49ec0448028826b1f641e7413187da05241ce82b2822b05345fb411183ba42a2086d1271fc2077488c40f983f23f82076c1f91fb903a604d92cb007e3f52071cba50252036e65f812b16e5035e812911501420692068c0d116b5034e06984670cd608348ec866f05120ac40428fe11fba09f404d87ed01621a3419a844716e5034e30a8006819f0f148f140cb874a0c6c11d822f248a46da05dc24106b102d60c58503041502060708080814702140bf4097a20643f40ed9100812b05643bb87da805b) (q (ReplayFast.packedGroup 6 0x40e68a8d170dc63072076c02d01da052434440ed805a021c01c804d022a051c0488113000e022c03a8521025e0ac41cd839d02ae15b4649404d805a02440cb882b0d121afc09481b70116021c048921b09c2001c097804d1056044c09a8661032e1f343e98067008600b405780390d6203b407b815d02060d6c0ab809b018232e20aed107210605dc7ef40ed8122088428f80ed276104a60488197029220ac016868881cf054402940b580e201ec34440af800e2bb201cc08b0122021c0854007810e022c04880390216039c0578007005a021c05a812081cf00e4071c08b010e4b4205ac0af000e00b404880b503121a2400a813c816b01ac045801d037a021c0458039012202d40ae4039815e001c035802d0116021c04880e300d21f4c3e68039003a1a2408881bd002a039a088d0a502223f02071c0870122044c0578007005a1a249bf8015027a48e41fe8e4e81731d1c09d40af810e022c04880e3002a009405c80af068e09040b140af8116021c0488015004a04a4003806b005a02bc3e987cd032e090401c801d037a03a68579057214a026c85887710aae00ea057c08b010e038c05c8091002a0094003802d015e01c4126811301d102be0468047015d02e603980b90dde1aba071c129010e001c016808b0122091c0b2801501c612b40744165802a022c0438247012200942568163800e00b404380911b36489c0574129800e107c0948ed1045a081a094c087002a107c003808b053600b40488129238608d4038808d008e03a2094c015012204f400380872192022c14d802d05ba0c3c116824706060e3c3e4803901d2489c023914124ca0b2401b828b01a209a2074c13d015f032404b817300ad001e0458087000e01ac0b14007802a00b4043808b012201ac0118169241e107c0a4812900d21f4c0eb808b00d605240438169083e04a400a80910046483c00380af219200b4043806902021f4c9c0803901361c5c0608193014d02be0358149011605a420f802d010e0c3c7c683c7258e1afc034400780d605240458169083e00540168087000e0c3c7c68449078e099496380ad0a1601a42e084cf089a1aa4074400780d605240458169005a43240458023002a021c132800700721e7c46b87d3015d05260458023010e024490d814881fb027440e80fc81a30a2c06d86e301a1038e0458091244e4a6c31686290f8a1f6a06dc0db065204b40714161810e056e83a8fb703ba41e20abc0e1010a00b47ec414d889a0e3a02fc04f0d22017a0a4c091022609440118169070e1cdc3ed41479fa644040f79102822b045483f41398fb6136c255413782260bec15684070155045608a9078826713bc8ec41298b5605a419092c682433f0485581f9214904660f790aa81f715dc7ec40b79f861daa053c119014e00b40a680912436013402880b7204a420409080fb209e37fc0db81712159048601680a7029a0464048921b00a24204891880b0242038459c812915b2030c0968b10825304ac59c41219016013c0458136823300b40538fdd225a07bc89140eda2e6114a053c02d0232029c076912c8233022c96840a7814e02de0168fdc814f02dc053802d021615ac840817111ae42b2053c5730b12162c053802d215a05c494f908121b24dfc0ad8771226d042e8dc927b0c520a1a05bc02d222900fe11a8241049241e4816906120ce026c83686850fc621f48e680b71fee042c83a803f0e521f4c842410b849241b4120809b08ee42040d5865503ce4a6c06040b7816e055c0f484d520ea214c8404037a0f219dc0ed907520ae4184833929b048608e4842906d0136192c978810b10fa473439480371fee11dc3a490808027048401691290026011c0949141244e00b408c8677014e191c02392bd20a6485c0468749026642c4038910b0216436a094c02d0026011c08c856b210e4af4094867720a604cc8858173242e42c2099d29b2276192c121823121ee436c3a79304825300b48944013823200b40099128824300b406e4119805a44ca08ac1ef1f6d03563fa80d4821f0eac270410987a60f640c7808b0f9a46dc0b440e98fa61ad416240e58ee201a416e823b048a05b404d80e501d10326064907e81f33f9407c8fd6820f43b40ed90e881eb44c4111912681d303a4196809a81bb44a489981db2235036686a81db21a5035638b8241048e1a8a064d07903b641d2060c21b05ad02fe326810a817b1d245a340898cae042a003c089000d02be1698006815b22b400340a3a272001a01ac035000d00e601c800681334b7c0034093a27a001a048c59b000d022e2ca8006810f167c003407f8c0a001a03ac1c5000d01ae0e3800680cf1844003405d8bca001a027c5e3000d012e1b388848087183c003402f800e178c343805e8037446c7f181f92265004e0f78fe2801f001c2ca800700360594009840b005e1bdc11482270c2a012c007402f800e004c00d802f038a083c0b4821108161f1c10882fd04b6013c2a48325229a010c09082cd046a225c3b5404f842610fc78d82290cd20e12021c549064a1e048a682cd12221afc3eb9088805f001c0b2821304220bf4107881f0816096c0c687c50fce1df41f182cd0726023433e802e8037001c2ca80070026084c0878211041e207c00a81c5025e05a42cf808d005a015200bc0850a49004e003861505fa) (ReplayFast.packedGroup 6 0x235a013c0870116000400780e3095a00b40904001801e00040168027214a021c0078001005a00ac013909b006e04443e68007012208d41c790b10096424201bc111086a091c84b4027800e022c01e804900a600dc097809102a22fbc0138b4c806f014c024802b0f9a00040078091007e013401b85670279014e003808b025e014c01bc02b010e003c01687cd006e016608082bf02ea03ea01bc02b02a601243e9802d010e024412080250176026c01b8c9880a70544024802b0f9a00b40008091071e014c2b3813d046a1a22029c0870122014c5f74049800e021c045809100ea04bc0a88bef0092014e0508be2809300ac01680750122022c003812f02a22fbc3e98725007a1f34000800f010e014c15c8be10bb20122029c00f0f9a022c003812f00ea02440a88bef02a61f4c39280870bae01245e887fd0d7e33ea026c04d0aee43ec0b99072809b43fc0b99076809314e434e838f0ac601242ad890711da08d408082bf02ea15dc02d4049824605cc04c92c3020100f601587cd0fa61a740008007010e022c048803d00ea1c94097815100c22fbc5ea8bd70ac614e405085d70092241c1a8855b07f62f0a024c8ed15ce0214104403d800e022c0978087001e0004016802b0fa600f402987cd000e022c0488153009a012402e87f50016158c44284e680a7003c00380870122048c0b98521026a0904080404d82a601fc0268567084e0e3c09e81c100ee08d4078404d910a334c6688cd916ee14e42eb86c480930404012906c807b00ac3e687d30002001c0438091007e05440308bef1696158c09580a3007a2f5a01fc007011604ba01ec15117de2d2c5ea85390bb219ec05080588057003c0168087012e01a4000800701160244097805702e6032402a931b004a01c403a802b0312001c073402b8e7600ac070910f224202fc86a402b82a22faa00fccfb016a0182005c09103121c9409e400389c205a403a920e8003003c016800b00d21f343e9808b000205a401180070122000c08b92c924ba20dc01e4003801e00b400580690d621aec13b86bf010e1f4c086810101160004011816900ce010c0a280070122007c001802b007e262c08282f0807f1c5c05381930fda0e740b3402b801e01a400f86bf010e1f3415f87d3021a04041af80070116099c0498053047e00ac21a814f02620392015c10102b605bc04d832f01fd000e00780690d7e1aec3e980870202001c0458091040208ec049814f00a608fc00184350c020af40d98865120600ac3a680b9035e029a015cccb1a520d4468e401f8f9a1f4c09a88390452033a005c08b0002008c04392168003019c016800f010e022c0488075036e06e400f921708fe18dc012802b008a026c000800b0fa61f3411a82470d7e0e2c1e382a5007e00dc05180d501a2035c144400b812e032414482b1065e002c811901f12124082005c1d5015202c40598b6d03ca049c050886f2096443c032800a8003021c045801f0c6e485c022809100ea00940dc8067005a003c0c4813503ea1b2c000834900c605043cd822d042e146c0bf8f390339007e003808b036e01d4016800f012201a43e987cd003e483c024813d09c200f60c486bf01961a54292401f810e003c03487cd057e1f4c08687710202001c045812f003e0ca409a803d02ee3f647ea81cf2696254c39a82290f9e056201ec00f02c1007e043800f00d21f3415f87d3021a1dc408080070122056c03481770666148421a814f1faa08ec01e855703d6026a007c087012200e4016800f041a202c911889f022a1a2406980750291003e007804d005a024400f92270c5218ac333852709e9007e007804d005a021c0488113003e1d940368250803f003c018804d010e0244089801f0e0e08dc12a401f810e0134048811304a2003c016804d0eda022c0338043015e021c048801e81030464854406d801e01340338043015e021c0458091228204cc333805100da18d4163848309b60ad2036c6f3012a052a00fc2c10d261ce40dd862b00d9003e02680870122044c003800f244e4a6c38487db0f66007c1ac9245024602449138667010e011c95e8083008600b4045812f011a485c03881c1110202ac1ed8cfb02f621348a8890d146a02045f440ab815601840a88153016b1ff45e840aba1561d24856401f809a024400792270cce00e40438047022602ac90b801e81570244043800f00aa044c016809b253600dc6654055895e4c6a01bc0c12211007e016808d095e02d412682dd05921d2401b85132159003e007801f005a021c003808b01221a2409e807504fe0154097401f801e00e4016804d010e051c048800701160ab40a4811500ea148409782b1073a055c65c400f805a01340438067008602bc04881130116003c36583590d12309409c87370f36008c0dc84e1099e15448f1400f81560624007802d010e010c0578091000e0144593923902364c4400f831d04e207f41e693130a4a0c440798694801f00b402680870086024408980070116003c05580c50e6e0d6492282fb0185031602886890ada1382061c25104aa03140e540ab809a021c04580910226030c20393110156037c612400f807200b40268087028e02440898007011603b402891df027a450413f800f014e04bc081839d199605543fe8157196d040e081815701c2026c57882732041))) (q (ReplayFast.packedGroup 6 0x9a001c1370005004601680010fb2021c3e88013011600743eb857702a63f6489380850fda0eac58e400b848603ac3b64007805a00043ec808701160244003810b0229001e0028031005a00043e887d9010e022c04880070eda1d9400e800b002a0c1462293108017042c0054007805a021c0489141002a00440038dad1b7100466dd81711d15001e048808722820054006802d00021f443ec808b000e00442d891b900150056000808b021d004604880872282003400891d9104a04cc01680010fa21f640458075002a0094021812f056a1024005c013004e05c407d400787620002002c02d00021f5c3ec8087012200143f2805d15ca0624178800b0e4a0f2c003803501fa450400680110cce489c09981150086102415a4007800200143eb800b005a1f6404380070106003c03488d70241001e00280010fae1c940058093031200b43ec80870122001c0008087048600b43eb87d10fb2024431f823d013624fc41f801719960a2c626820504d6419a00bc74f0e86041c43d90f4800f03e47ea8fb70aae02746604005805a00043ec8087011602440028007003e45042568043004601ac00e80171fb6049446b80791fbe04840e0874302a607ea011c007011612b400280870116001c048801f2282008c012802d00021f6401f8120804b000404581f680470ecc000401f810e022c00691b8800f0014003802d010e00043ec8069012245040288115104a04cc4c7808b0086007c011806b07620092011c02d010e00043ec806900a20454048808b0046009c01f83af075206f42d8402781023f0200fc01107be152c8dd4007800a00b400087d9010e022c04880eb003a001c00483b107560ecc02b80c902a2054c0128075003d009614580db0ffa1482002c005004a00a40008087048600b43eb87d90116024400e800700120ec41d5823d053a009c02380f502fe015c064850b0fda064c0a98338804f0004043824307660eac003802d0fb2023400c802f004e14da017c08b005d00a60128005011600a4017c01d0002021c11882430fa21f64009802d0fae02440038009076208f4665809b005e489c32386290c561cbc0199085025a3592019c771066a415c2bb815320be41f4832836b20f500be07a8335019100a60208001010e090c01687d90a6e001c04683ab07660064013c08b00021f6400e802d015601fc2db80f6804b00043ec8087000a00b43eb808b014e00740128749226244847ed87ed01c2021459d4025811600140168001003a021c05387d7168e02140ab8d590fda3f82002c08b095a021c053802d00021f5c3ec8091007200140128085004e444c89887ed105d009e04280bc804b3f6c07c8fd50e921fb46a780a11ac5001604380010fa200b43ec801b014e022c37787d70122142c02f88d723720484146800f1fb603e47e3817d1fbe1924002400f82e241fc0fc907480130004043809107620152003c001010e022c1d58636800300b4012808b010e009c96887d3001e024401981010012000c0008435029e08ec1ac81de80030094045800902d200040278027037201d40c7800f01221aec3588277006e05ac00385c10b6a114c3bf8509052e496a003c0270d621aec13b800f01160094004816900021afc0178091010e001c3e980330006063c03a8029009e01fc43c85cb099e03342a983bf02b900de35886bb04ee01fc0c7804f023e04748c780cc805301ec11480f106b21482004c087001e022c01392d1004a00cc0808001000e002435f820f045e00bc0a78435077e04ea004c00f004e00943e687d30002013c00386bf0d761ac40848009005206648c185c10b6a0f14284808f0396031c3dc402984ee0004027809108a600a426780430b95002613b8001009e024403f84270012114c8c780288067009c000800f010e022c03792170c6e13c40118427046a1aec35880ad00121c62012c08b010e009c96887cd000e04bc012815f2135009600780270066021c3e68091004a01541208007011604bc96887d301d205cc83c8577210d00960138033010e1ac435d82410fa60004027800f012204d46369245004a063420389910052133c0d085088067021c045802725a2003c08887cd000e01640974027801e001c043808b0122009c03486ef025e235c090815102a61a248dc90b3164e01d41c78bd2804f021c007808b000212b404b8033073a009c02b806f01224c2c278808d0c6e03242858045004601d401b87db06b211340d48ccb0ffa036a01bc033010e003c0458001095a025c0138057261610cc037808d004601d427880ad099e18dc213850b073a020c04887c9006e2dd40778cc0806f0624031879b069207640ff4033804e003c043808b000212b402b806f000e024498584f1011a18dc06480ad0a160114011842700ea14840fa831b0d961e6c740851a804f022c256808b010e003c00080070122025c0b980c900aa06240138071164e0a3403a812f015a142c0a884c517de00fc0a98151012e05cc0a2873b029a0d845e880e10bfe1f7c2ec910f22423d0486a80890065009e043800f012e05cc98d80c88003019c01e8087011600040488027031e01fc04f4027806e009c043808b0002001c85986ef071e04bc0a980a5025d00fe073823e807b021c0168001006e022c013800f25a212b40a181751b7500de000802b810e) (q (ReplayFast.packedGroup 3 0x14003800900fa048400680191fb600b400087d9010e024400783b1027d00261218073016d001e00087d90006021c01680690012032400387d701ea1f4488980dd0ee2155c01d823d0135001e043802d0002000c3ec80690486002c08381db0cee1f5c07a864b000a1cec34f89350e6a001c11880d8800f021c00087d9005a1f4406e808b00421f8c02b80072095002e00087d90fae000c016808701ea192c0348243000a1cec3e8808b01ba43b433a869f126a1cd411890d500421f8c02b904d000f06dc0fb40038122021c00087d9005a001400580310116001c02891410eca029c001895d005a00043ec80870022) (ReplayFast.packedGroup 2 0x5a00043eb87d10fb2021c04580050e76000c00386ef0012006c005800f0026048400881f9001a434a008c0f91f8e0dbc00840138056001a008c7710cea1edc461893b0685003e326864b2231003633a869f245e0082005c0870116001c8dc800300021f64016808b010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39792 : (runProg 6 (evenMask 217) (s39792,get4 s39792 0) p39792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h63 h64 h72 h76 h80 h84 h103 h108 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39792 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3284 64),Z6921,(R u1 Z3 1)⟩,⟨Z934,Z4334,Z934,Z934⟩,⟨(R u93 Z1529 93),Z5429,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z6086,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z139,Z3503,(R Z7267 u40 40),Z139⟩,⟨Z1124,Z4576,Z1124,Z1124⟩,⟨(R Z1812 u103 103),(R (R Z5571 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z6254,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z365,Z3688,(R Z7697 u40 40),Z365⟩,⟨Z1231,(R Z4816 u72 72),Z1231,Z1231⟩,⟨Z1967,Z5711,Z1967,Z1967⟩,⟨Z2773,Z6494,Z2773,Z2773⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3890,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1401,(R (R Z5137 u63 63) u127 127),Z1401,Z1401⟩,⟨(R Z2214 u44 44),Z5886,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2942,Z6676,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,(R Z7001 u40 40),(R u65 Z29 65)⟩,⟨Z988,Z4382,Z988,Z988⟩,⟨(R u93 Z1581 93),Z5458,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z6124,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z244,Z3550,Z7350,Z244⟩,⟨Z1146,Z4655,Z1146,Z1146⟩,⟨Z1847,Z5601,Z1847,Z1847⟩,⟨(R Z2651 u20 20),Z6360,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z455,Z3758,(R Z7770 u40 40),Z455⟩,⟨(R u93 Z1292 93),(R Z4849 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2000 u40 40),Z5741,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2803,Z6526,Z2803,Z2803⟩⟩,⟨⟨(R u80 Z708 80),(R Z4027 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1440,Z5173,Z1440,Z1440⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5968,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u124 Z2984 124),Z6725,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,(R Z7120 u40 40),(R u65 Z62 65)⟩,⟨(R u84 Z1031 84),Z4430,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u80 Z1649 80),(R (R Z5493 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2518 113),Z6164,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z290,Z3594,(R Z7531 u40 40),Z290⟩,⟨Z1181,(R (R Z4718 u63 63) u127 127),Z1181,Z1181⟩,⟨(R u108 Z1864 108),(R (R Z5637 u63 63) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u84 Z2673 84),Z6410,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z510,Z3808,Z7846,Z510⟩,⟨Z1341,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1341,Z1341⟩,⟨(R u109 Z2110 109),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2844,(R Z6569 u40 40),Z2844,Z2844⟩⟩,⟨⟨Z776,Z4146,Z776,Z776⟩,⟨(R u29 Z1477 29),Z5235,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6010,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3034 124),(R Z6771 u40 40),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3458,(R Z7219 u40 40),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4494,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1736,Z5526,Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R Z6204 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z316,Z3641,Z7638,Z316⟩,⟨Z1204,(R Z4766 u72 72),Z1204,Z1204⟩,⟨(R Z1947 u40 40),Z5675,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2748,Z6452,Z2748,Z2748⟩⟩,⟨⟨Z556,Z3855,Z556,Z556⟩,⟨Z1362,Z5113,Z1362,Z1362⟩,⟨Z2161,(R (R Z5846 u63 63) u127 127),Z2161,Z2161⟩,⟨Z2882,(R Z6612 u40 40),Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4206,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1498 93),Z5283,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z6052,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6860 u40 40),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3318,Z6956,(R u1 Z11 1)⟩,⟨(R Z959 u20 20),Z4342,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1533 93),Z5433,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6094,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u84 Z177 84),Z3528,Z7285,(R u84 Z177 84)⟩,⟨Z1133,Z4595,Z1133,Z1133⟩,⟨(R Z1817 u103 103),(R (R Z5580 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R Z6262 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3713,(R Z7709 u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u84 Z1238 84),(R Z4824 u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1972,Z5720,Z1972,Z1972⟩,⟨Z2777,(R Z6502 u40 40),Z2777,Z2777⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z3990 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1407,Z5146,Z1407,Z1407⟩,⟨(R u108 Z2223 108),Z5906,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2956,Z6683,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3361,Z7029,(R u65 Z34 65)⟩,⟨(R u84 Z1019 84),(R Z4392 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1593 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6132,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z251,Z3566,(R Z7362 u40 40),Z251⟩,⟨Z1151,(R (R Z4671 u63 63) u127 127),Z1151,Z1151⟩,⟨Z1851,Z5610,Z1851,Z1851⟩,⟨(R u124 Z2659 124),(R Z6369 u40 40),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u12 Z471 12),Z3762,(R Z7774 u40 40),(R u12 Z471 12)⟩,⟨Z1307,(R (R (R Z4858 u63 63) u72 72) u127 127),Z1307,Z1307⟩,⟨Z2068,Z5748,Z2068,Z2068⟩,⟨(R Z2812 u63 63),(R Z6538 u40 40),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4042 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u124 Z1446 124),(R (R Z5182 u63 63) u127 127),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2302 45),Z5982,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z2988 124),(R Z6740 u40 40),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3403,Z7125,(R u65 Z66 65)⟩,⟨(R u84 Z1035 84),Z4450,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5502 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6180,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3614,(R Z7543 u40 40),(R Z294 u72 72)⟩,⟨Z1190,(R (R Z4731 u63 63) u127 127),Z1190,Z1190⟩,⟨(R u45 Z1879 45),Z5648,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2687 49),(R Z6418 u40 40),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u12 Z515 12),Z3818,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1348,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1348,Z1348⟩,⟨(R u109 Z2128 109),(R (R Z5806 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2851 64),Z6580,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z819 80),Z4162,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1486 93),Z5249,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6020,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6818,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3464,Z7238,(R u1 Z103 1)⟩,⟨Z1101,(R (R Z4512 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1760,Z5537,Z1760,Z1760⟩,⟨(R u113 Z2555 113),Z6218,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z326,Z3649,(R Z7644 u40 40),Z326⟩,⟨Z1211,(R Z4774 u72 72),Z1211,Z1211⟩,⟨Z1951,Z5688,Z1951,Z1951⟩,⟨Z2754,Z6460,Z2754,Z2754⟩⟩,⟨⟨(R Z561 u76 76),Z3866,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1370,Z5117,Z1370,Z1370⟩,⟨(R u108 Z2176 108),(R (R Z5856 u63 63) u127 127),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2890 u128 128),(R Z6620 u40 40),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z906 u20 20),Z4238,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1502 29),(R Z5288 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z6058,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6889,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z6973,(R u65 Z21 65)⟩,⟨(R u84 Z968 84),Z4356,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1553,Z5439,Z1553,Z1553⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6104,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3536,(R Z7324 u40 40),(R u1 Z195 1)⟩,⟨Z1138,Z4616,Z1138,Z1138⟩,⟨Z1828,Z5589,Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6276,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3721,Z7735,(R u1 Z414 1)⟩,⟨(R Z1251 u72 72),(R (R Z4830 u72 72) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1976,(R Z5726 u103 103),Z1976,Z1976⟩,⟨Z2781,Z6512,Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z3996 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1411,(R (R Z5156 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2241,Z5942,Z2241,Z2241⟩,⟨(R Z2968 u60 60),Z6694,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,Z7057,(R u1 Z38 1)⟩,⟨(R u84 Z1023 84),Z4406,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u64 Z1615 64),Z5475,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u113 Z2510 113),(R Z6140 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z262,Z3574,(R Z7375 u40 40),Z262⟩,⟨Z1160,(R (R Z4692 u63 63) u127 127),Z1160,Z1160⟩,⟨(R u108 Z1855 108),Z5623,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6378,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z491,Z3767,(R Z7805 u40 40),Z491⟩,⟨Z1322,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1322,Z1322⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R (R Z5767 u63 63) u103 103) u127 127),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2835 u127 127),Z6550,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4122,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5192 u63 63) u127 127),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2308 45),Z5990,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2997,Z6753,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,(R Z7148 u40 40),(R u65 Z70 65)⟩,⟨(R u84 Z1039 84),Z4464,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5509,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),Z6188,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z298,Z3618,Z7576,Z298⟩,⟨Z1195,(R Z4756 u72 72),Z1195,Z1195⟩,⟨(R u109 Z1906 109),Z5654,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6430,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3837,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1353,Z5090,Z1353,Z1353⟩,⟨Z2145,(R (R Z5816 u63 63) u127 127),Z2145,Z2145⟩,⟨Z2867,Z6588,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4184,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1490 93),Z5256,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6032,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6823,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,Z7245,(R u65 Z117 65)⟩,⟨Z1112,Z4546,Z1112,Z1112⟩,⟨Z1765,Z5554,Z1765,Z1765⟩,⟨Z2575,Z6228,Z2575,Z2575⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3672,(R Z7661 u40 40),(R (R Z348 u72 72) u103 103)⟩,⟨Z1221,(R Z4802 u72 72),Z1221,Z1221⟩,⟨Z1957,(R (R Z5697 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2762,Z6472,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z567 12),Z3875,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1381,Z5122,Z1381,Z1381⟩,⟨Z2187,(R (R Z5865 u63 63) u127 127),Z2187,Z2187⟩,⟨(R u49 Z2895 49),Z6656,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4252 u63 63) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1506 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z6064,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3205 u128 128),Z6905,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R Z6984 u40 40),(R u65 Z25 65)⟩,⟨(R u84 Z972 84),(R (R Z4367 u63 63) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u29 Z1564 29),Z5449,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),Z6114,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3543,Z7341,(R u65 Z226 65)⟩,⟨Z1142,(R Z4644 u103 103),Z1142,Z1142⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5597 u63 63) u127 127),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2617 113),Z6288,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3737,(R Z7745 u40 40),(R u65 Z440 65)⟩,⟨Z1278,(R Z4838 u72 72),Z1278,Z1278⟩,⟨Z1995,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1995,Z1995⟩,⟨Z2785,Z6520,Z2785,Z2785⟩⟩,⟨⟨(R Z693 u16 16),(R Z4012 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u12 Z1416 12),(R (R Z5164 u63 63) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2279 108),Z5960,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 Z2975 124),Z6719,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,(R Z7099 u40 40),(R u1 Z42 1)⟩,⟨(R u84 Z1027 84),(R (R Z4419 u63 63) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u80 Z1638 80),(R Z5483 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2514 113),Z6154,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z269,Z3582,(R Z7504 u40 40),Z269⟩,⟨Z1172,(R (R Z4707 u63 63) u127 127),Z1172,Z1172⟩,⟨(R u108 Z1859 108),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2667 84),Z6402,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z506 u76 76),Z3795,(R Z7810 u40 40),(R Z506 u76 76)⟩,⟨Z1329,(R (R Z4876 u72 72) u103 103),Z1329,Z1329⟩,⟨(R u45 Z2084 45),(R (R Z5782 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6558,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z756 80),Z4136,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1471 29),Z5229,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2316 109),(R Z5998 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3023 u60 60),Z6758,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,Z7185,(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z4470,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1729,Z5519,Z1729,Z1729⟩,⟨(R u49 Z2531 49),Z6196,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z308,Z3633,(R Z7607 u40 40),Z308⟩,⟨Z1199,(R (R Z4760 u72 72) u103 103),Z1199,Z1199⟩,⟨Z1931,Z5661,Z1931,Z1931⟩,⟨Z2734,Z6440,Z2734,Z2734⟩⟩,⟨⟨Z531,Z3848,Z531,Z531⟩,⟨Z1357,Z5098,Z1357,Z1357⟩,⟨(R Z2157 u44 44),(R Z5833 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2873,Z6596,Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4194,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1494 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z6038,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z6848 u40 40),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R Z7257 u40 40),(R u65 Z127 65)⟩,⟨Z1118,Z4556,Z1118,Z1118⟩,⟨Z1789,(R Z5562 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6246,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3679,Z7680,(R Z352 u103 103)⟩,⟨(R Z1226 u20 20),(R Z4809 u72 72),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1963,Z5703,Z1963,Z1963⟩,⟨Z2769,Z6480,Z2769,Z2769⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3879,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1388,Z5129,Z1388,Z1388⟩,⟨(R Z2210 u44 44),Z5875,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2928 113),Z6664,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z925 84),Z4320,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1510 29),Z5419,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),(R Z6072 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,Z6911,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R (R Z3289 u60 60) u63 63) 64),(R Z6924 u40 40),(R u1 Z4 1)⟩,⟨Z936,Z4336,Z936,Z936⟩,⟨(R u93 Z1530 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2397 45),Z6088,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z141,Z3505,(R Z7268 u40 40),Z141⟩,⟨Z1125,(R (R Z4587 u63 63) u127 127),Z1125,Z1125⟩,⟨(R Z1813 u103 103),(R (R Z5576 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),Z6256,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3708,(R Z7706 u40 40),(R Z374 u16 16)⟩,⟨(R u84 Z1232 84),(R (R Z4818 u72 72) u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1968,(R (R Z5716 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2774,Z6496,Z2774,Z2774⟩⟩,⟨⟨Z618,(R Z3982 u72 72),Z618,Z618⟩,⟨Z1403,Z5139,Z1403,Z1403⟩,⟨(R u108 Z2217 108),Z5890,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2946,Z6680,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,(R Z7010 u40 40),(R u65 Z30 65)⟩,⟨(R u84 Z1016 84),Z4383,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1582 93),Z5459,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2499 49),Z6126,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z247,Z3561,Z7351,Z247⟩,⟨Z1147,Z4660,Z1147,Z1147⟩,⟨Z1848,Z5602,Z1848,Z1848⟩,⟨(R (R Z2652 u20 20) u60 60),Z6362,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z459,Z3759,(R Z7771 u40 40),Z459⟩,⟨(R u93 Z1293 93),(R Z4852 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2001 u40 40),(R (R Z5742 u63 63) u127 127),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2806,Z6528,Z2806,Z2806⟩⟩,⟨⟨(R u80 Z709 80),(R Z4030 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u84 Z1441 84),Z5174,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2297 45),Z5974,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2985 124),Z6736,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,Z7122,(R u65 Z63 65)⟩,⟨(R u84 Z1032 84),Z4436,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1654 u128 128),(R (R Z5498 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2519 113),Z6170,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z291,Z3595,(R Z7540 u40 40),Z291⟩,⟨Z1184,(R (R Z4719 u63 63) u127 127),Z1184,Z1184⟩,⟨Z1867,(R (R Z5642 u63 63) u127 127),Z1867,Z1867⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6412,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z511 u76 76),Z3811,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1342,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1342,Z1342⟩,⟨(R u109 Z2116 109),Z5797,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2845 64),(R Z6570 u40 40),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4150,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1483 29),Z5236,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z6012,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3035 124),(R Z6798 u40 40),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,Z7227,(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z4506,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1737,Z5527,Z1737,Z1737⟩,⟨(R u113 Z2552 113),Z6210,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3642,Z7640,Z320⟩,⟨Z1205,(R (R (R Z4767 u63 63) u72 72) u127 127),Z1205,Z1205⟩,⟨(R Z1948 u40 40),(R (R Z5679 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2749,Z6454,Z2749,Z2749⟩⟩,⟨⟨Z557,Z3856,Z557,Z557⟩,⟨Z1364,(R (R Z5114 u63 63) u127 127),Z1364,Z1364⟩,⟨(R Z2162 u44 44),Z5848,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2885,(R Z6614 u40 40),Z2885,Z2885⟩⟩,⟨⟨Z883,Z4210,Z883,Z883⟩,⟨(R u93 Z1499 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6054,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6861 u40 40),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,Z6960,(R u1 Z18 1)⟩,⟨(R Z960 u20 20),Z4344,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1534 93),Z5434,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z6096,Z2435,Z2435⟩⟩,⟨⟨(R u84 Z183 84),Z3531,(R Z7312 u40 40),(R u84 Z183 84)⟩,⟨Z1134,Z4602,Z1134,Z1134⟩,⟨Z1818,(R (R Z5583 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R Z6264 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3715,(R Z7710 u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u84 Z1240 84),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1973,Z5723,Z1973,Z1973⟩,⟨Z2778,(R Z6504 u40 40),Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z3991 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1408,(R (R Z5147 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u108 Z2224 108),Z5907,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2963,Z6684,Z2963,Z2963⟩⟩⟩,⟨⟨⟨Z35,Z3363,Z7041,Z35⟩,⟨(R u84 Z1020 84),Z4401,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1604 u127 127),Z5464,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2507 113),Z6134,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z256,Z3569,(R Z7371 u40 40),Z256⟩,⟨Z1154,(R (R Z4672 u63 63) u127 127),Z1154,Z1154⟩,⟨(R u108 Z1852 108),(R (R Z5616 u63 63) u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2660,(R Z6370 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R u12 Z472 12),Z3763,Z7789,(R u12 Z472 12)⟩,⟨Z1309,(R Z4859 u72 72),Z1309,Z1309⟩,⟨Z2070,(R (R Z5749 u63 63) u127 127),Z2070,Z2070⟩,⟨Z2817,(R Z6540 u40 40),Z2817,Z2817⟩⟩,⟨⟨Z722,(R (R (R Z4046 u63 63) u72 72) u127 127),Z722,Z722⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5185,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2303 45),Z5984,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2989,Z6742,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3410,(R Z7129 u40 40),(R u65 Z67 65)⟩,⟨(R u84 Z1036 84),Z4454,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5504,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6182,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3615,(R Z7544 u40 40),(R Z295 u72 72)⟩,⟨Z1191,(R (R Z4732 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u45 Z1880 45),(R (R Z5649 u63 63) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2705,(R Z6420 u40 40),Z2705,Z2705⟩⟩,⟨⟨(R u12 Z516 12),Z3821,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1349,Z5062,Z1349,Z1349⟩,⟨Z2133,Z5809,Z2133,Z2133⟩,⟨Z2853,Z6582,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4166,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1487 93),(R Z5250 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6022,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3082 124),Z6819,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,Z7239,(R u1 Z104 1)⟩,⟨Z1107,Z4526,Z1107,Z1107⟩,⟨Z1761,(R (R Z5541 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6220,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z340,Z3651,Z7646,Z340⟩,⟨Z1215,(R (R (R Z4783 u63 63) u72 72) u127 127),Z1215,Z1215⟩,⟨Z1953,Z5691,Z1953,Z1953⟩,⟨Z2755,(R Z6462 u40 40),Z2755,Z2755⟩⟩,⟨⟨(R Z562 u76 76),Z3868,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1374,Z5118,Z1374,Z1374⟩,⟨(R u108 Z2177 108),(R (R Z5859 u63 63) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2891 u128 128),(R Z6622 u40 40),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),Z4240,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1503 29),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),Z6059,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,(R Z6893 u40 40),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R Z6974 u40 40),(R u65 Z22 65)⟩,⟨(R u84 Z969 84),Z4362,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1554 29),Z5441,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2476 80),Z6105,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u1 Z207 1),Z3538,Z7332,(R u1 Z207 1)⟩,⟨Z1139,(R (R Z4618 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1834,(R Z5590 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6278,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3722,(R Z7742 u40 40),(R u1 Z415 1)⟩,⟨Z1254,(R Z4831 u72 72),Z1254,Z1254⟩,⟨Z1989,(R Z5727 u103 103),Z1989,Z1989⟩,⟨Z2782,Z6513,Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4006 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1412,Z5158,Z1412,Z1412⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5954,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R Z2970 u60 60),Z6696,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R Z7060 u40 40),(R u1 Z39 1)⟩,⟨(R u84 Z1024 84),Z4408,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u64 Z1619 64),Z5476,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u113 Z2511 113),Z6146,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z263,Z3575,Z7390,Z263⟩,⟨Z1165,Z4695,Z1165,Z1165⟩,⟨Z1856,(R (R Z5624 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u84 Z2664 84),Z6382,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z495,Z3774,(R Z7806 u40 40),Z495⟩,⟨Z1323,(R Z4871 u72 72),Z1323,Z1323⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5773 u63 63) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2836 u103 103),Z6552,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z747 u16 16),Z4130,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5213,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2312 45),Z5992,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,Z6754,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3436,(R Z7150 u40 40),(R u65 Z71 65)⟩,⟨(R u84 Z1040 84),(R (R Z4466 u63 63) u127 127),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5511,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z6190,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3619,(R Z7589 u40 40),(R Z299 u72 72)⟩,⟨Z1196,(R Z4757 u72 72),Z1196,Z1196⟩,⟨(R Z1920 u103 103),Z5656,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),Z6432,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3842,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1354,Z5092,Z1354,Z1354⟩,⟨Z2153,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2153,Z2153⟩,⟨Z2869,Z6590,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4186 u63 63) u127 127),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1491 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z6034,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z6831 u40 40),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,Z7248,(R u65 Z118 65)⟩,⟨Z1114,(R (R Z4550 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1770,(R (R Z5558 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2576 49),Z6238,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3674,(R Z7662 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1222 u20 20),(R Z4803 u72 72),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1960,Z5698,Z1960,Z1960⟩,⟨Z2763,Z6474,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z568 12),Z3876,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1383,Z5125,Z1383,Z1383⟩,⟨Z2189,(R (R Z5868 u63 63) u127 127),Z2189,Z2189⟩,⟨Z2916,Z6658,Z2916,Z2916⟩⟩,⟨⟨(R u84 Z922 84),Z4314,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1507 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z6066,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3206 u128 128),Z6906,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,Z6987,(R u65 Z26 65)⟩,⟨Z979,(R (R Z4368 u63 63) u127 127),Z979,Z979⟩,⟨(R u29 Z1565 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2494 49),Z6118,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3545,(R Z7345 u40 40),(R u65 Z232 65)⟩,⟨Z1143,(R (R (R Z4647 u63 63) u103 103) u127 127),Z1143,Z1143⟩,⟨(R (R Z1844 u40 40) u44 44),Z5598,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2626,Z6350,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),Z3738,(R Z7746 u40 40),(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),(R Z4840 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,Z5733,Z1996,Z1996⟩,⟨Z2786,Z6521,Z2786,Z2786⟩⟩,⟨⟨(R Z694 u16 16),(R Z4016 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u12 Z1419 12),(R Z5166 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5962,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z2976 124),Z6721,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,Z7107,(R u1 Z43 1)⟩,⟨(R u84 Z1028 84),(R (R Z4420 u63 63) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u80 Z1640 80),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2515 113),Z6156,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z270,Z3585,Z7509,Z270⟩,⟨Z1175,(R (R Z4708 u63 63) u127 127),Z1175,Z1175⟩,⟨Z1860,Z5632,Z1860,Z1860⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6404,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z507 u76 76),Z3797,(R Z7815 u40 40),(R Z507 u76 76)⟩,⟨Z1330,(R (R Z4881 u72 72) u103 103),Z1330,Z1330⟩,⟨(R u45 Z2089 45),(R (R Z5785 u63 63) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2840,Z6560,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z757 80),Z4138,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1472 29),Z5230,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2317 109),(R Z6000 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3028 124),Z6762,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,Z7186,(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z4472,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1733,(R (R Z5520 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u49 Z2532 49),Z6198,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z309,Z3635,(R Z7610 u40 40),Z309⟩,⟨Z1200,(R Z4761 u72 72),Z1200,Z1200⟩,⟨Z1943,(R (R Z5662 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2742,Z6442,Z2742,Z2742⟩⟩,⟨⟨Z550,Z3849,Z550,Z550⟩,⟨Z1358,(R (R Z5101 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2158 u44 44),(R (R (R Z5834 u63 63) u103 103) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2876,(R Z6606 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4196,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z6040,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6857 u40 40),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,Z7260,(R u65 Z128 65)⟩,⟨Z1119,(R Z4560 u103 103),Z1119,Z1119⟩,⟨Z1799,(R Z5564 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z6248,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z354,Z3680,Z7688,Z354⟩,⟨(R Z1227 u20 20),(R (R (R Z4812 u63 63) u72 72) u127 127),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1964,(R (R Z5704 u63 63) u127 127),Z1964,Z1964⟩,⟨Z2770,Z6482,Z2770,Z2770⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3881,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1394,Z5131,Z1394,Z1394⟩,⟨(R Z2211 u44 44),Z5878,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2933 113),Z6666,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z926,Z4330,Z926,Z926⟩,⟨Z1526,Z5422,Z1526,Z1526⟩,⟨(R u45 Z2384 45),Z6078,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3278 64),Z6912,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 (R Z3290 u60 60) 64),Z6947,(R u1 Z6 1)⟩,⟨(R Z957 u20 20),(R Z4338 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1531 93),Z5431,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6090,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3506,(R Z7269 u40 40),(R u12 Z159 12)⟩,⟨Z1128,(R (R Z4588 u63 63) u127 127),Z1128,Z1128⟩,⟨(R Z1814 u103 103),Z5577,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),Z6258,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3710,(R Z7707 u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u84 Z1234 84),(R Z4821 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1969,Z5718,Z1969,Z1969⟩,⟨Z2775,Z6498,Z2775,Z2775⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z3983 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1404,Z5141,Z1404,Z1404⟩,⟨(R u108 Z2219 108),Z5899,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2952,Z6681,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R Z7011 u40 40),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),Z4384,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1590 93),Z5460,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2503 49),Z6128,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z249,Z3563,(R Z7354 u40 40),Z249⟩,⟨Z1148,Z4668,Z1148,Z1148⟩,⟨(R u108 Z1849 108),Z5603,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6366,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z460 12),Z3760,(R Z7772 u40 40),(R u12 Z460 12)⟩,⟨(R u93 Z1299 93),(R Z4854 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2002 u40 40),Z5745,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2810,Z6534,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z710 80),(R Z4034 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u124 Z1443 124),Z5176,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2298 45),Z5978,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z2986 124),Z6738,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,Z7123,(R u65 Z64 65)⟩,⟨(R u84 Z1033 84),Z4442,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5499,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z6172,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z292,Z3602,(R Z7541 u40 40),Z292⟩,⟨Z1186,(R (R Z4720 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1871,Z5645,Z1871,Z1871⟩,⟨Z2681,Z6414,Z2681,Z2681⟩⟩,⟨⟨Z512,Z3813,Z512,Z512⟩,⟨Z1343,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1343,Z1343⟩,⟨(R u109 Z2121 109),Z5800,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2847,(R Z6572 u40 40),Z2847,Z2847⟩⟩,⟨⟨(R u80 Z807 80),Z4154,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1484 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6014,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3051 u127 127),Z6809,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,Z7229,(R u1 Z101 1)⟩,⟨Z1091,(R (R Z4510 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1749,(R (R Z5531 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z6212,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z321,Z3644,Z7641,Z321⟩,⟨Z1209,(R Z4769 u72 72),Z1209,Z1209⟩,⟨Z1949,(R Z5682 u103 103),Z1949,Z1949⟩,⟨Z2750,Z6456,Z2750,Z2750⟩⟩,⟨⟨(R Z559 u76 76),Z3857,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1368,Z5115,Z1368,Z1368⟩,⟨(R u108 Z2166 108),(R (R Z5849 u63 63) u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2887 u128 128),(R Z6616 u40 40),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z904 u20 20),Z4216,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1500,(R Z5286 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z6056,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6871,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,Z6971,(R u65 Z19 65)⟩,⟨Z962,Z4350,Z962,Z962⟩,⟨(R u93 Z1535 93),Z5436,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6102,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3533,Z7320,(R (R Z189 u72 72) u76 76)⟩,⟨Z1135,Z4603,Z1135,Z1135⟩,⟨Z1821,(R (R Z5586 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z6270,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z3716,Z7725,Z406⟩,⟨Z1242,(R Z4827 u72 72),Z1242,Z1242⟩,⟨Z1974,(R (R Z5724 u63 63) u127 127),Z1974,Z1974⟩,⟨Z2779,Z6510,Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z3992 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1409,Z5148,Z1409,Z1409⟩,⟨(R u108 Z2225 108),Z5935,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2965,Z6690,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3368,(R Z7045 u40 40),(R u1 Z36 1)⟩,⟨(R u84 Z1021 84),Z4402,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1606,(R (R Z5472 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6136,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z259,Z3570,(R Z7372 u40 40),Z259⟩,⟨Z1155,Z4686,Z1155,Z1155⟩,⟨(R u108 Z1853 108),Z5618,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u84 Z2661 84),(R Z6371 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u12 Z475 12),Z3764,(R Z7803 u40 40),(R u12 Z475 12)⟩,⟨Z1316,(R (R Z4860 u72 72) u103 103),Z1316,Z1316⟩,⟨Z2073,(R (R Z5752 u63 63) u127 127),Z2073,Z2073⟩,⟨Z2820,Z6546,Z2820,Z2820⟩⟩,⟨⟨Z724,(R (R (R Z4047 u63 63) u72 72) u127 127),Z724,Z724⟩,⟨(R u84 Z1450 84),(R (R Z5186 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2304 45),Z5986,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2991,Z6744,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,(R Z7137 u40 40),(R u65 Z68 65)⟩,⟨(R u84 Z1037 84),Z4456,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5505 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6184,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3616,Z7559,(R Z296 u72 72)⟩,⟨Z1192,(R Z4753 u72 72),Z1192,Z1192⟩,⟨Z1894,(R (R Z5652 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u113 Z2708 113),Z6426,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z517 12),Z3823,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1350,(R (R Z5072 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2136,(R (R Z5810 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u64 Z2855 64),Z6584,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4170,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1488 93),Z5253,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6024,Z2329,Z2329⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6820,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,(R Z7240 u40 40),(R u65 Z115 65)⟩,⟨Z1108,Z4530,Z1108,Z1108⟩,⟨Z1762,Z5547,Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6222,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,Z3656,(R Z7652 u40 40),Z343⟩,⟨Z1216,(R Z4799 u72 72),Z1216,Z1216⟩,⟨Z1954,(R (R Z5692 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2756,(R Z6464 u40 40),Z2756,Z2756⟩⟩,⟨⟨(R Z563 u76 76),Z3873,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1375,Z5120,Z1375,Z1375⟩,⟨(R u108 Z2178 108),(R (R Z5862 u63 63) u127 127),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2892 u128 128),(R Z6624 u40 40),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z908,(R (R Z4250 u63 63) u127 127),Z908,Z908⟩,⟨(R u29 Z1504 29),Z5296,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2362 109),Z6060,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3169 64),Z6901,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,Z6976,(R u65 Z23 65)⟩,⟨(R u84 Z970 84),Z4364,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1555 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6106,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩⟩,⟨⟨Z218,Z3540,Z7334,Z218⟩,⟨Z1140,(R (R Z4619 u63 63) u127 127),Z1140,Z1140⟩,⟨(R (R Z1840 u40 40) u44 44),Z5592,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2615 113),Z6280,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z429,Z3733,(R Z7743 u40 40),Z429⟩,⟨(R u29 Z1255 29),(R Z4836 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1990,(R Z5728 u103 103),Z1990,Z1990⟩,⟨Z2783,Z6516,Z2783,Z2783⟩⟩,⟨⟨Z671,(R Z4008 u72 72),Z671,Z671⟩,⟨Z1413,Z5159,Z1413,Z1413⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5956,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R Z2972 u60 60),Z6704,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,Z7064,(R u1 Z40 1)⟩,⟨(R u84 Z1025 84),Z4416,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u64 Z1624 64),Z5479,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2512 113),Z6148,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3578,(R Z7493 u40 40),Z267⟩,⟨Z1167,(R (R Z4705 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1857,(R Z5627 u103 103),Z1857,Z1857⟩,⟨(R u124 Z2665 124),Z6386,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z502,Z3793,(R Z7808 u40 40),Z502⟩,⟨Z1327,(R Z4874 u72 72),Z1327,Z1327⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5778 u63 63) u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6554,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z748 u16 16),Z4132,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1469 29),Z5217,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z5994,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3015,Z6755,Z3015,Z3015⟩⟩⟩,⟨⟨⟨Z87,Z3437,Z7165,Z87⟩,⟨(R u84 Z1041 84),(R (R Z4467 u63 63) u127 127),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1712,Z5512,Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z6192,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3620,(R Z7597 u40 40),Z300⟩,⟨Z1197,(R Z4758 u72 72),Z1197,Z1197⟩,⟨Z1924,Z5657,Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6434,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z524,Z3843,Z524,Z524⟩,⟨Z1355,Z5093,Z1355,Z1355⟩,⟨Z2154,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2154,Z2154⟩,⟨Z2870,Z6592,Z2870,Z2870⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4187 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),Z5259,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z6035,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3093 124),(R Z6840 u40 40),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,(R Z7249 u40 40),(R u65 Z125 65)⟩,⟨Z1116,(R (R Z4551 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1774,(R Z5560 u103 103),Z1774,Z1774⟩,⟨(R u49 Z2577 49),Z6242,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3675,(R Z7663 u40 40),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1223 u20 20),(R Z4804 u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1961,Z5700,Z1961,Z1961⟩,⟨Z2764,Z6476,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z573 12),Z3877,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1384,(R (R Z5126 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2203,(R (R Z5871 u63 63) u127 127),Z2203,Z2203⟩,⟨(R u113 Z2921 113),Z6660,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z923 84),Z4316,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1508 29),(R (R Z5309 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2381,Z6068,Z2381,Z2381⟩,⟨(R Z3207 u128 128),Z6907,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,Z6989,(R u65 Z27 65)⟩,⟨Z980,Z4380,Z980,Z980⟩,⟨(R u29 Z1567 29),(R Z5456 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2495 49),Z6120,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3546,Z7347,(R u65 Z233 65)⟩,⟨Z1144,(R (R (R Z4648 u63 63) u103 103) u127 127),Z1144,Z1144⟩,⟨Z1845,Z5599,Z1845,Z1845⟩,⟨Z2628,Z6354,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z3741,Z7757,(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),(R Z4847 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1998 u40 40),Z5734,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2787,Z6522,Z2787,Z2787⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4020 u72 72) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u12 Z1425 12),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5964,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z2978,Z6722,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3393,(R Z7110 u40 40),(R u1 Z44 1)⟩,⟨(R u84 Z1029 84),Z4422,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u80 Z1644 80),Z5489,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2516 113),Z6158,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z281,Z3589,(R Z7514 u40 40),Z281⟩,⟨Z1177,Z4714,Z1177,Z1177⟩,⟨(R u108 Z1861 108),Z5633,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u124 Z2671 124),Z6406,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z508 u76 76),Z3799,Z7835,(R Z508 u76 76)⟩,⟨Z1333,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z1333,Z1333⟩,⟨(R u45 Z2090 45),(R (R Z5788 u63 63) u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2841,Z6562,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z758 80),Z4140,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1473 29),Z5231,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z6006,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3029 124),Z6766,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,(R Z7207 u40 40),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4476,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1734,Z5521,Z1734,Z1734⟩,⟨(R u113 Z2549 113),Z6200,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z310,Z3637,Z7625,Z310⟩,⟨Z1201,(R Z4763 u72 72),Z1201,Z1201⟩,⟨(R Z1945 u40 40),(R (R Z5671 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2743,Z6444,Z2743,Z2743⟩⟩,⟨⟨Z551,Z3850,Z551,Z551⟩,⟨Z1359,Z5109,Z1359,Z1359⟩,⟨(R Z2159 u44 44),(R (R (R Z5837 u63 63) u103 103) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2878,(R Z6608 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4198,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),Z5279,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z6046,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,(R Z6858 u40 40),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,Z7261,(R u65 Z129 65)⟩,⟨Z1120,Z4562,Z1120,Z1120⟩,⟨Z1801,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1801,Z1801⟩,⟨(R u49 Z2587 49),Z6250,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z356,Z3682,(R Z7689 u40 40),Z356⟩,⟨(R u84 Z1228 84),(R Z4813 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1965,(R (R Z5707 u63 63) u127 127),Z1965,Z1965⟩,⟨Z2771,Z6484,Z2771,Z2771⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3887,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1395,Z5132,Z1395,Z1395⟩,⟨(R Z2212 u44 44),Z5879,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2934 113),Z6668,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z927,Z4332,Z927,Z927⟩,⟨(R u93 Z1527 93),Z5425,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6080,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3279 64),Z6913,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,(R Z6951 u40 40),(R u1 Z8 1)⟩,⟨(R Z958 u20 20),(R Z4340 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1532 93),Z5432,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z6092,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3527,(R Z7270 u40 40),(R Z164 u20 20)⟩,⟨Z1131,Z4594,Z1131,Z1131⟩,⟨Z1815,Z5579,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z6260,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3712,(R Z7708 u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1236,(R Z4822 u72 72),Z1236,Z1236⟩,⟨Z1971,Z5719,Z1971,Z1971⟩,⟨Z2776,Z6500,Z2776,Z2776⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z3984 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1406,Z5142,Z1406,Z1406⟩,⟨(R u108 Z2220 108),Z5902,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2953,Z6682,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R Z7013 u40 40),(R u65 Z32 65)⟩,⟨(R u84 Z1018 84),Z4388,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1591 93),Z5462,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z6130,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z250,Z3564,Z7356,Z250⟩,⟨Z1149,(R (R Z4670 u63 63) u127 127),Z1149,Z1149⟩,⟨Z1850,(R (R Z5607 u63 63) u127 127),Z1850,Z1850⟩,⟨(R (R Z2654 u20 20) u60 60),Z6368,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u12 Z463 12),Z3761,(R Z7773 u40 40),(R u12 Z463 12)⟩,⟨Z1304,(R Z4855 u72 72),Z1304,Z1304⟩,⟨Z2067,(R (R Z5746 u63 63) u127 127),Z2067,Z2067⟩,⟨(R Z2811 u63 63),Z6536,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4036 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u84 Z1444 84),(R (R Z5177 u63 63) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2299 45),Z5980,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2987 124),Z6739,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3401,Z7124,(R u65 Z65 65)⟩,⟨(R u84 Z1034 84),Z4446,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5501,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z6178,Z2522,Z2522⟩⟩,⟨⟨Z293,Z3613,(R Z7542 u40 40),Z293⟩,⟨Z1187,(R (R Z4730 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u45 Z1873 45),(R (R Z5646 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),Z6416,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z513 12),Z3816,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1347,(R (R (R Z4900 u63 63) u72 72) u127 127),Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R (R Z5801 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2849 64),Z6578,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 Z813 80),Z4156,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1485 93),Z5247,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6016,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3080 124),(R Z6810 u40 40),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,(R Z7230 u40 40),(R u1 Z102 1)⟩,⟨Z1095,(R (R Z4511 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1759,Z5536,Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z6216,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z323,Z3645,Z7643,Z323⟩,⟨Z1210,(R Z4773 u72 72),Z1210,Z1210⟩,⟨(R Z1950 u40 40),(R (R (R Z5686 u63 63) u103 103) u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2752,Z6458,Z2752,Z2752⟩⟩,⟨⟨(R Z560 u76 76),Z3861,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1369,Z5116,Z1369,Z1369⟩,⟨(R u108 Z2175 108),(R (R Z5852 u63 63) u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2888 u128 128),(R Z6618 u40 40),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z905 u20 20),Z4226,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1501 29),(R Z5287 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z6057,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6876,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,Z6972,(R u65 Z20 65)⟩,⟨(R u84 Z967 84),Z4354,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1536 93),Z5438,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6103,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩⟩,⟨⟨Z194,Z3534,Z7323,Z194⟩,⟨Z1137,Z4608,Z1137,Z1137⟩,⟨Z1822,Z5587,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z6272,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3719,(R Z7733 u40 40),(R u1 Z408 1)⟩,⟨(R u84 Z1245 84),(R Z4829 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1975,(R Z5725 u103 103),Z1975,Z1975⟩,⟨Z2780,Z6511,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z3994 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1410,Z5150,Z1410,Z1410⟩,⟨Z2235,Z5939,Z2235,Z2235⟩,⟨(R Z2967 u60 60),Z6692,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,Z7056,(R u1 Z37 1)⟩,⟨(R u84 Z1022 84),Z4403,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u64 Z1613 64),Z5474,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 Z2509 113),(R Z6138 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z261,Z3572,(R Z7374 u40 40),Z261⟩,⟨Z1158,(R (R Z4691 u63 63) u127 127),Z1158,Z1158⟩,⟨Z1854,Z5621,Z1854,Z1854⟩,⟨(R u124 Z2662 124),(R Z6372 u40 40),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z478,Z3765,(R Z7804 u40 40),Z478⟩,⟨Z1321,(R Z4866 u72 72),Z1321,Z1321⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5760 u63 63) u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6548,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4048 u63 63) u72 72) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u124 Z1452 124),(R (R Z5189 u63 63) u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2306 45),Z5988,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2992,Z6748,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,(R Z7147 u40 40),(R u65 Z69 65)⟩,⟨(R u84 Z1038 84),Z4462,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5508 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),Z6186,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3617,Z7567,(R Z297 u72 72)⟩,⟨Z1193,(R Z4755 u72 72),Z1193,Z1193⟩,⟨(R u109 Z1905 109),Z5653,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6428,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3830,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1351,Z5089,Z1351,Z1351⟩,⟨Z2144,(R (R Z5813 u63 63) u127 127),Z2144,Z2144⟩,⟨(R u64 Z2858 64),Z6586,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4182,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1489 93),Z5254,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6030,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3087 124),(R Z6821 u40 40),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,Z7242,(R u65 Z116 65)⟩,⟨Z1111,Z4534,Z1111,Z1111⟩,⟨Z1763,(R (R Z5550 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z6224,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3661,Z7654,(R Z347 u72 72)⟩,⟨Z1217,(R Z4800 u72 72),Z1217,Z1217⟩,⟨Z1956,Z5696,Z1956,Z1956⟩,⟨Z2757,Z6470,Z2757,Z2757⟩⟩,⟨⟨Z564,Z3874,Z564,Z564⟩,⟨Z1380,Z5121,Z1380,Z1380⟩,⟨Z2182,Z5864,Z2182,Z2182⟩,⟨Z2893,Z6654,Z2893,Z2893⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4251 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1505 29),(R (R Z5297 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z6062,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,Z6903,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,Z6979,(R u65 Z24 65)⟩,⟨(R u84 Z971 84),(R (R Z4366 u63 63) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1556 29),Z5445,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z6108,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3542,(R Z7335 u40 40),(R u65 Z221 65)⟩,⟨Z1141,(R (R Z4620 u63 63) u127 127),Z1141,Z1141⟩,⟨(R Z1842 u44 44),Z5593,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2616 113),Z6284,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,(R Z7744 u40 40),(R u65 Z434 65)⟩,⟨(R u29 Z1267 29),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1994,(R Z5730 u103 103),Z1994,Z1994⟩,⟨Z2784,Z6518,Z2784,Z2784⟩⟩,⟨⟨(R Z692 u16 16),(R Z4010 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1414,Z5160,Z1414,Z1414⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5958,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z2973 124),Z6714,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,(R Z7087 u40 40),(R u1 Z41 1)⟩,⟨(R u84 Z1026 84),(R (R Z4418 u63 63) u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1627 u16 16),(R (R Z5480 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2513 113),Z6150,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z268,Z3581,Z7501,Z268⟩,⟨Z1169,(R (R Z4706 u63 63) u127 127),Z1169,Z1169⟩,⟨(R u108 Z1858 108),(R Z5630 u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2666,Z6392,Z2666,Z2666⟩⟩,⟨⟨Z504,Z3794,(R Z7809 u40 40),Z504⟩,⟨Z1328,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1328,Z1328⟩,⟨(R Z2082 u72 72),Z5781,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6556,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z755 80),Z4134,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1470 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z5996,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z6756 u40 40),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨Z88,Z3451,(R Z7180 u40 40),Z88⟩,⟨Z1042,(R (R Z4468 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1723,Z5516,Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z6194,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z303,Z3632,Z7599,Z303⟩,⟨Z1198,(R Z4759 u72 72),Z1198,Z1198⟩,⟨Z1930,Z5658,Z1930,Z1930⟩,⟨Z2731,Z6436,Z2731,Z2731⟩⟩,⟨⟨Z528,Z3847,Z528,Z528⟩,⟨Z1356,Z5096,Z1356,Z1356⟩,⟨Z2156,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2156,Z2156⟩,⟨Z2872,Z6594,Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4188 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),Z5266,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6036,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6845,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z7255,(R u65 Z126 65)⟩,⟨Z1117,(R (R Z4552 u63 63) u127 127),Z1117,Z1117⟩,⟨Z1788,(R Z5561 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2578 49),Z6244,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3677,(R Z7665 u40 40),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1224 u20 20),(R Z4808 u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1962,(R (R Z5701 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2768,Z6478,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z579 12),Z3878,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1385,Z5127,Z1385,Z1385⟩,⟨Z2209,Z5874,Z2209,Z2209⟩,⟨(R u113 Z2927 113),Z6662,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z924 84),Z4318,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1509 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,(R Z6070 u40 40),Z2382,Z2382⟩,⟨(R Z3208 u128 128),(R Z6909 u40 40),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R Z6993 u40 40),(R u65 Z28 65)⟩,⟨Z981,Z4381,Z981,Z981⟩,⟨(R u93 Z1580 93),Z5457,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2496 49),Z6122,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3547,Z7348,(R u65 Z239 65)⟩,⟨Z1145,Z4650,Z1145,Z1145⟩,⟨(R u108 Z1846 108),(R Z5600 u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6358,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3756,Z7761,(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1999 u40 40),(R (R Z5737 u63 63) u127 127),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2797,Z6524,Z2797,Z2797⟩⟩,⟨⟨Z696,(R Z4022 u72 72),Z696,Z696⟩,⟨(R (R Z1435 u20 20) u60 60),Z5172,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5966,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z2983 124),(R Z6723 u40 40),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3394,Z7112,(R u1 Z45 1)⟩,⟨(R u84 Z1030 84),Z4426,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u80 Z1646 80),Z5490,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2517 113),Z6160,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z282,Z3591,(R Z7523 u40 40),Z282⟩,⟨Z1180,Z4716,Z1180,Z1180⟩,⟨(R u108 Z1862 108),Z5636,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6408,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R Z509 u76 76),Z3800,Z7844,(R Z509 u76 76)⟩,⟨Z1337,(R Z4887 u72 72),Z1337,Z1337⟩,⟨(R u45 Z2095 45),(R Z5791 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u64 Z2842 64),Z6564,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z759 80),Z4142,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1474 29),(R (R Z5234 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z6008,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3033 124),Z6770,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,Z7218,(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4490,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1735,Z5522,Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R Z6202 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z314,Z3639,(R Z7635 u40 40),Z314⟩,⟨Z1203,(R Z4764 u72 72),Z1203,Z1203⟩,⟨(R Z1946 u40 40),Z5674,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2744,Z6450,Z2744,Z2744⟩⟩,⟨⟨Z555,Z3854,Z555,Z555⟩,⟨Z1360,Z5110,Z1360,Z1360⟩,⟨(R Z2160 u44 44),(R (R Z5842 u63 63) u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2879,(R Z6610 u40 40),Z2879,Z2879⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4202,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1497 93),Z5280,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z6050,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6859 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,(R Z7266 u40 40),(R u65 Z130 65)⟩,⟨Z1121,Z4566,Z1121,Z1121⟩,⟨Z1811,Z5567,Z1811,Z1811⟩,⟨(R u49 Z2588 49),Z6252,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z359,Z3684,Z7695,Z359⟩,⟨Z1229,(R Z4815 u72 72),Z1229,Z1229⟩,⟨Z1966,Z5710,Z1966,Z1966⟩,⟨Z2772,Z6488,Z2772,Z2772⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3889,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1400,Z5133,Z1400,Z1400⟩,⟨(R Z2213 u44 44),Z5883,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u113 Z2939 113),Z6674,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z929,Z4333,Z929,Z929⟩,⟨(R u93 Z1528 93),Z5426,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),Z6082,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3280 64),Z6914,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39792 ok39792)
