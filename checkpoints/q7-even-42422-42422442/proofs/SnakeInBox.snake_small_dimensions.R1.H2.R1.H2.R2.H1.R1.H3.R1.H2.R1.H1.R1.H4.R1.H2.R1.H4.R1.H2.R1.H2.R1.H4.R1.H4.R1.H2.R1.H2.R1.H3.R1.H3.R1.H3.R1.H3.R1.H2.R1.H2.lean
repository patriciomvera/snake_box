import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s37018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905775554745) (lf 7231916391796985692180) (lf 57349)) (node (lf 100617059360903) (lf 900827138461597726) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592311) (lf 9298023790048298139676) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 792718756500865044) (lf 6376054815) (lf 6376054815))) (node (node (lf 145140366778374) (lf 3326217) (lf 9076861025044543668262) (lf 145140366778374)) (node (lf 130304007577765) (lf 1116998271643877440) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028805) (lf 138549740404814) (lf 7047028805) (lf 7047028805)) (node (lf 860263) (lf 1130517867491098672) (lf 860263) (lf 860263))) (node (node (lf 14161436819) (lf 3440961) (lf 14161436819) (lf 14161436819)) (node (lf 8929043885775664726162) (lf 95668115193886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465227) (lf 7896161332227578953792) (lf 5436465227) (lf 5436465227)) (node (lf 139104127590605) (lf 5534653800828964536328) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164980977407000588) (lf 3219847) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 66524816023605) (lf 109963377180726) (lf 66524816023605) (lf 66524816023605)) (node (lf 122060220809366) (lf 1107970729612066824) (lf 122060220809366) (lf 122060220809366)) (node (lf 136905641205941) (lf 8560036924712169029644) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1335443) (lf 2056435) (lf 9002749780780306956310) (lf 1335443)) (node (lf 128104447402121) (lf 116561320149076) (lf 128104447402121) (lf 128104447402121)) (node (lf 17114325175) (lf 9150395795362336374814) (lf 17114325175) (lf 17114325175)) (node (lf 15101305041) (lf 1130538756333289492) (lf 15101305041) (lf 15101305041))) (node (node (lf 11476770955) (lf 3440925) (lf 9002893914660080746552) (lf 11476770955)) (node (lf 61026049810471) (lf 1144024267454660680) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874249) (lf 783720898397323308) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004680) (lf 1130531062167699512) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14295408773) (lf 3375437) (lf 14295408773) (lf 14295408773)) (node (lf 101716973740197) (lf 12215189558) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513254010252525640) (lf 9371900862525073948744) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17114718383) (lf 7231916385199915925512) (lf 17114718383) (lf 17114718383))) (node (node (lf 15100797085) (lf 1597608) (lf 15100797085) (lf 15100797085)) (node (lf 12416622761) (lf 138551351017536) (lf 12416622761) (lf 12416622761)) (node (lf 1549304248956272724) (lf 1130511268005314572) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 65428660084791) (lf 8707745985290935238668) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 11074084997) (lf 1148555360443678910) (lf 9076897045045469675542) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 94568939372588) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1613893) (lf 95668786544686) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1130538756467507222) (lf 1892547) (lf 1892547))) (node (node (lf 112711552966797) (lf 3162407) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 1117010368419266646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 9298077842039919706156) (lf 13758980235) (lf 13758980235)) (node (lf 16712016041) (lf 1107993270875504708) (lf 16712016041) (lf 16712016041))) (node (node (lf 12282224791) (lf 3359067) (lf 12282224791) (lf 12282224791)) (node (lf 31339772796967) (lf 112161729380396) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 9372081019704308629600) (lf 1744981) (lf 1744981)) (node (lf 1071986469257216176) (lf 9076734907762302648328) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1400995) (lf 1597518) (lf 1400995) (lf 1400995)) (node (lf 1564843) (lf 139651667968076) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 1130538755796418572) (lf 2056403) (lf 2056403)) (node (lf 135805995245751) (lf 7231862345302922264590) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 122887) (lf 3187075) (lf 7674728330355460833316) (lf 122887)) (node (lf 26941055082509) (lf 1135006073083625524) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747289221) (lf 1144019869743693888) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 1130511269750145062) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 3424565) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953460911) (lf 94568469331996) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082885) (lf 7527091336166825705524) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792429645) (lf 1130537662458789992) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1515669) (lf 3309929) (lf 1515669) (lf 1515669)) (node (lf 135802102669479) (lf 123156980039726) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 792718755695558664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867093) (lf 8781316788803793485836) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8412526040113757855906) (lf 774708756574732316) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8389107765) (lf 136354475212896) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 1130511268139532302) (lf 15101305045) (lf 15101305045)) (node (lf 991351) (lf 9003056021156922195982) (lf 991351) (lf 991351))))) (node (node (node (node (lf 1106053) (lf 1121531563521933496) (lf 9002839851673342902292) (lf 1106053)) (node (lf 8486285992611741450374) (lf 94569275613228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228309039) (lf 9371846795140289593372) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 882790749048438804) (lf 15101321431) (lf 15101321431))) (node (node (lf 110512261111943) (lf 3162383) (lf 7674728336952530599984) (lf 110512261111943)) (node (lf 8707709976289488486564) (lf 1144019869408149568) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416009) (lf 1135023665605214292) (lf 5436416009) (lf 5436416009)) (node (lf 7449927719) (lf 1130533260654116912) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190509587) (lf 3178821) (lf 46731190509587) (lf 46731190509587)) (node (lf 29140480991253) (lf 109961766567966) (lf 29140480991253) (lf 29140480991253)) (node (lf 61028331806735) (lf 9298167925027583557696) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 7674476113383164837896) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537312397) (lf 3506557) (lf 10537312397) (lf 10537312397)) (node (lf 1405189058732695604) (lf 117659958689846) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1108007568553951382) (lf 1130484879725854732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664330421) (lf 7674638245168773726220) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 872488965) (lf 114852565098911132447113276) (lf 9076545764274534137878) (lf 872488965)) (node (lf 101716168319113) (lf 123158389915744) (lf 101716168319113) (lf 101716168319113)) (node (lf 1581121) (lf 9150593953745941037086) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 792718756635082774) (lf 942181) (lf 942181))) (node (node (lf 7453250302387237781643) (lf 3359007) (lf 9076843020541638803512) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 1008918477656555596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595131529) (lf 7527082324569524437036) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361843598311496) (lf 1130534360702631992) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1237015) (lf 3539277) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 1376334) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 9372062992111659581512) (lf 15101206729) (lf 15101206729)) (node (lf 16040960233) (lf 7231952413996934955016) (lf 16040960233) (lf 16040960233))) (node (node (lf 1581213) (lf 13087653934) (lf 1581213) (lf 1581213)) (node (lf 136902151184553) (lf 116561655005256) (lf 136902151184553) (lf 136902151184553)) (node (lf 1007709) (lf 1044920335097200652) (lf 1007709) (lf 1007709)) (node (lf 113038991888536552793096246) (lf 8707908114877520871436) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 13221601413) (lf 8523849849) (lf 7674593222366639472676) (lf 13221601413)) (node (lf 11611234443) (lf 1116999921515298860) (lf 11611234443) (lf 11611234443)) (node (lf 46734412128261) (lf 900818892795478068) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 828752501791981604) (lf 1925283) (lf 1925283))) (node (node (lf 918828892453707914) (lf 3309863) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8781505959233624260750) (lf 1135030262339436640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388921925) (lf 7527082325669036064814) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 1062963871671484496) (lf 1925227) (lf 1925227))) (node (node (lf 14429905047) (lf 3490139) (lf 14429905047) (lf 14429905047)) (node (lf 65424767508519) (lf 123156845821996) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852433477) (lf 129752774959212) (lf 7852433477) (lf 7852433477)) (node (lf 1990771) (lf 5460875833932270125068) (lf 1990771) (lf 1990771))) (node (node (lf 10773132750418740527108) (lf 14362894422) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1466523) (lf 16643981390) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 1130485979371716622) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805189939383) (lf 9002749776382260445198) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 8781587017975575740452) (lf 9597689991)) (node (lf 33538124849165) (lf 1008906383028650038) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670170696942895236) (lf 963880282695057480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1130531060959739942) (lf 16443580645) (lf 16443580645))) (node (node (lf 95667109314694) (lf 3178809) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953460905) (lf 105563585773596) (lf 12953460905) (lf 12953460905)) (node (lf 130306155323589) (lf 900818886755680308) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 1130534364192292972) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1269787) (lf 3244397) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 100067638165556) (lf 135802505322663) (lf 135802505322663)) (node (lf 712787) (lf 882790748243132424) (lf 712787) (lf 712787)) (node (lf 112434676557187077582389300) (lf 6789077436038792790028) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1368103) (lf 900827138327379996) (lf 1368103) (lf 1368103)) (node (lf 12953559221) (lf 139654620758136) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 1130531059349127182) (lf 16980353237) (lf 16980353237)) (node (lf 8121147449) (lf 6051207677487115059220) (lf 8121147449) (lf 8121147449))))) (node (node (node (node (lf 1597573) (lf 136905574121656) (lf 9003056024455457079316) (lf 1597573)) (node (lf 101716168335525) (lf 107215269986368) (lf 101716168335525) (lf 101716168335525)) (node (lf 8523341871) (lf 900812295054622750) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 1044920335634071572) (lf 14967038111) (lf 14967038111))) (node (node (lf 13490266249) (lf 3195157) (lf 9076680886557006659632) (lf 13490266249)) (node (lf 8707709976289488437388) (lf 109962102161480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416069) (lf 1144031964371599446) (lf 5436416069) (lf 5436416069)) (node (lf 16040927463) (lf 1130537658700693552) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182981059645083369476) (lf 3293509) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64325255864357) (lf 117658348077086) (lf 64325255864357) (lf 64325255864357)) (node (lf 6375989263) (lf 9372081002112122585152) (lf 6375989263) (lf 6375989263)) (node (lf 61030076637231) (lf 9076428662987640897544) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10551960982613777399830) (lf 3473791) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953526455) (lf 139650191573046) (lf 12953526455) (lf 12953526455)) (node (lf 6510272585) (lf 1130494775330652172) (lf 6510272585) (lf 6510272585)) (node (lf 9150688575524852891828) (lf 9002803818478277361676) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1409392645) (lf 1139548161054572732) (lf 9076590800270807924758) (lf 1409392645)) (node (lf 128105521225897) (lf 138551552704636) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953575601) (lf 864785697729937452) (lf 12953575601) (lf 12953575601)) (node (lf 13060808272824844976162) (lf 936833944711200790) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 42333143932933) (lf 3490079) (lf 9002947964452679057476) (lf 42333143932933)) (node (lf 131403519221927) (lf 136352529055822) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249731208) (lf 7379562415175108132908) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257833) (lf 1130517868833275972) (lf 15638257833) (lf 15638257833))) (node (node (lf 30238650327047) (lf 3178833) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702859460773) (lf 16644374648) (lf 134702859460773) (lf 134702859460773)) (node (lf 7718232147) (lf 1117010363385823310) (lf 7718232147) (lf 7718232147)) (node (lf 16040927409) (lf 8560172030501967134728) (lf 16040927409) (lf 16040927409))) (node (node (lf 123158188507292) (lf 12886237248) (lf 123158188507292) (lf 123158188507292)) (node (lf 417835) (lf 138551887888456) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1062934733606715404) (lf 1810635) (lf 1810635)) (node (lf 140204444672231) (lf 6051198666989325418510) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 7231862348606289805445) (lf 8523817025) (lf 7674638258362913259556) (lf 7231862348606289805445)) (node (lf 15771984011) (lf 900827139535339566) (lf 15771984011) (lf 15771984011)) (node (lf 11953940565910847266820) (lf 1144013272673927220) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1876069) (lf 1130517866685792292) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750411) (lf 3457325) (lf 25840603750411) (lf 25840603750411)) (node (lf 167129056133164) (lf 1135043456478969976) (lf 167129056133164) (lf 167129056133164)) (node (lf 59928820162629) (lf 7379562416274619760686) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1130537660848177232) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551422750854) (lf 3162467) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 98967723868206) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 1130481580922486792) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 7231763265011608305676) (lf 16443662547) (lf 16443662547))) (node (node (lf 99517413531813) (lf 16643981347) (lf 99517413531813) (lf 99517413531813)) (node (lf 9224227824150015983770) (lf 123159530176596) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 747682759824424974) (lf 8389402717) (lf 8389402717)) (node (lf 9150697582724241866934) (lf 7231916388498450808846) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 9076861023945032040484) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 105564055650368) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839118343) (lf 1144024267790205000) (lf 5839118343) (lf 5839118343)) (node (lf 15906676933) (lf 1130534359494672422) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 3359035) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 116558702215196) (lf 3557187603) (lf 3557187603)) (node (lf 121509793800333) (lf 9150449851752004452406) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 1108015261108060268) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1286299) (lf 3482023) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651925142) (lf 12080234548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986667543) (lf 1044920334828765192) (lf 7986667543) (lf 7986667543)) (node (lf 136905641320629) (lf 8781325796003048243212) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10847144912192639614982) (lf 1144003926019784732) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12685058221) (lf 1144006674798854172) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 1098963530759962638) (lf 16980353181) (lf 16980353181)) (node (lf 8121131113) (lf 8559964871516177481748) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 1597575) (lf 1007731) (lf 6789140491931134230550) (lf 1597575)) (node (lf 97318121824393) (lf 112163273637964) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575583) (lf 6641611579735509680158) (lf 12953575583) (lf 12953575583)) (node (lf 6510338129) (lf 1071941933398343700) (lf 6510338129) (lf 6510338129))) (node (node (lf 5033271307) (lf 3277079) (lf 7674728341350577111096) (lf 5033271307)) (node (lf 61026184060967) (lf 963880284506996808) (lf 61026184060967) (lf 61026184060967)) (node (lf 4899512329) (lf 1135043456814514296) (lf 4899512329) (lf 4899512329)) (node (lf 16040911015) (lf 1130511270958104632) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537312389) (lf 3227975) (lf 10537312389) (lf 10537312389)) (node (lf 93089501971846011145191444) (lf 139648580960286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523156041) (lf 8265060189303468556360) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718443) (lf 6124994647185017716744) (lf 17114718443) (lf 17114718443))) (node (node (lf 105014031999119) (lf 10940022812) (lf 105014031999119) (lf 105014031999119)) (node (lf 16711622839) (lf 116561118134336) (lf 16711622839) (lf 16711622839)) (node (lf 8120967253) (lf 828747552983023628) (lf 8120967253) (lf 8120967253)) (node (lf 69827109511255) (lf 8707691942095406694412) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 4630683653) (lf 8523800687) (lf 8560226081394077073430) (lf 4630683653)) (node (lf 8560118009301034123428) (lf 878297596391964716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 869299194305118384) (lf 954857690277511212) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876163) (lf 1062934734277804054) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 3227941) (lf 9076861061328427384936) (lf 95118293049483)) (node (lf 131404458746023) (lf 1117009268907638868) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 7822320301741961707564) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 1130533261996294212) (lf 15638241481) (lf 15638241481))) (node (node (lf 10256777044238822162438) (lf 3211609) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857885867424759956) (lf 98967589650476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 9150593984532266614870) (lf 14295916691) (lf 14295916691)) (node (lf 15906513073) (lf 9076680864566774104072) (lf 15906513073) (lf 15906513073))) (node (node (lf 352291) (lf 13423370312) (lf 352291) (lf 352291)) (node (lf 1548459) (lf 117661435084876) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1130534357749841932) (lf 1827019) (lf 1827019)) (node (lf 136905775440055) (lf 8781325797102559870990) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 2617319431) (lf 8389402689) (lf 7231952429390097743908) (lf 2617319431)) (node (lf 59926672416811) (lf 1135014320159031342) (lf 59926672416811) (lf 59926672416811)) (node (lf 112713432342661) (lf 105564391194688) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 792724804284579878) (lf 7047258149) (lf 7047258149))) (node (node (lf 43433863667727) (lf 3211569) (lf 43433863667727) (lf 43433863667727)) (node (lf 106114751783085) (lf 1144052854756982908) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551661581) (lf 7896107279136445759534) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1130533264412213352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237129) (lf 3178857) (lf 1237129) (lf 1237129)) (node (lf 93696104730988573316399126) (lf 112161863598126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470204565) (lf 1130485978969063432) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 7231790286609372577804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125906229469349) (lf 16913031292) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575901) (lf 123159664394326) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 828747553117241358) (lf 6241820701) (lf 6241820701)) (node (lf 8121147509) (lf 9076626824669780443150) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 145136138895364) (lf 3211529) (lf 8560118003799113007142) (lf 145136138895364)) (node (lf 130303739125925) (lf 963875884313002048) (lf 130303739125925) (lf 130303739125925)) (node (lf 1468229559387750406) (lf 1135019267558703180) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 15369543845) (lf 1130504673351368752) (lf 15369543845) (lf 15369543845))) (node (node (lf 82814444134824463330082835) (lf 3522875) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12148170899) (lf 138548935098396) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 9372062982216054931510) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 1130538762373087342) (lf 15906676909) (lf 15906676909))) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 136351522422836) (lf 1515577) (lf 1515577)) (node (lf 7986667543) (lf 1071941932593037320) (lf 7986667543) (lf 7986667543)) (node (lf 139104933028069) (lf 8560027917512914272268) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 127005338443943) (lf 878296495940796446) (lf 127005338443943) (lf 127005338443943)) (node (lf 16980091053) (lf 7527055294175667142684) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 1130485979774369812) (lf 8523620447) (lf 8523620447)) (node (lf 8121032761) (lf 7231862348601457147924) (lf 8121032761) (lf 8121032761)))))) (node (node (node (node (node (lf 155653) (lf 136905775456441) (lf 9002803822876323872788) (lf 155653)) (node (lf 127005875364007) (lf 954852741804097566) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592303) (lf 7527172387765978988572) (lf 4362592303) (lf 4362592303)) (node (lf 8523604047) (lf 1130500273425743892) (lf 8523604047) (lf 8523604047))) (node (node (lf 145140366778372) (lf 3457291) (lf 7231952435987167510576) (lf 145140366778372)) (node (lf 103915460010125) (lf 1116999922857476160) (lf 103915460010125) (lf 103915460010125)) (node (lf 4899512329) (lf 139649252048974) (lf 4899512329) (lf 4899512329)) (node (lf 7047274535) (lf 1044931880975925296) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 3506497) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 98966650126366) (lf 1482805) (lf 1482805)) (node (lf 6376005711) (lf 9150539929242110165056) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590573) (lf 6124949611188743929864) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10478164998020038606868) (lf 3375485) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1405158271937331252) (lf 112162400469046) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1108007568553951382) (lf 1130538755527983112) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641074869) (lf 8707610877302113878028) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1597587) (lf 2056427) (lf 9076536757075279380502) (lf 1597587)) (node (lf 101716705222821) (lf 117659019165731) (lf 101716705222821) (lf 101716705222821)) (node (lf 17114325167) (lf 9371756724247253647390) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 738675561106538518) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624254603) (lf 3473693) (lf 8560226100085774745656) (lf 13624254603)) (node (lf 34637770711055) (lf 1144024269602144328) (lf 34637770711055) (lf 34637770711055)) (node (lf 7047028745) (lf 6715425585324827770924) (lf 7047028745) (lf 7047028745)) (node (lf 1621361843598311524) (lf 1062950677531951160) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 14295670933) (lf 3391821) (lf 14295670933) (lf 14295670933)) (node (lf 99517816152213) (lf 12886278208) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513262256791076936) (lf 8265105225299742343240) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203773485231) (lf 7674638242969750470664) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1581215) (lf 11544059948) (lf 1581215) (lf 1581215)) (node (lf 136901614280873) (lf 139650862661696) (lf 136901614280873) (lf 136901614280873)) (node (lf 1549304248285167688) (lf 936833944040112140) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 69826975162423) (lf 8781532961585907662860) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 13221568645) (lf 1148555360443547838) (lf 6494001601647080685604) (lf 13221568645)) (node (lf 1400875) (lf 107213927071788) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 1008901985317683246) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 747687708499165220) (lf 1892515) (lf 1892515))) (node (node (lf 774704907278172292) (lf 3211559) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781442908838841073806) (lf 1144031966183538774) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772246155) (lf 963864884029276204) (lf 15772246155) (lf 15772246155)) (node (lf 15638012073) (lf 1130538759554515012) (lf 15638012073) (lf 15638012073))) (node (node (lf 14429708439) (lf 3391835) (lf 14429708439) (lf 14429708439)) (node (lf 34638441930791) (lf 11543363628) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704933445) (lf 9372081032898448162936) (lf 5704933445) (lf 5704933445)) (node (lf 130857723101360) (lf 8707908112678497615880) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1466531) (lf 14228414548) (lf 1466531) (lf 1466531)) (node (lf 1564827) (lf 14227767374) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 698139315632504846) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 7674584203072756809742) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2617434119) (lf 3195139) (lf 8560172045895129923620) (lf 2617434119)) (node (lf 59926672416805) (lf 864791194952532022) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172896167502018) (lf 918844286421270600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 936839992360697894) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911367) (lf 3359031) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751766697) (lf 95667980976156) (lf 106114751766697) (lf 106114751766697)) (node (lf 130306155323595) (lf 7379562419573154644020) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930162339885) (lf 1108013062084804712) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12416360585) (lf 3342697) (lf 12416360585) (lf 12416360585)) (node (lf 135802102669463) (lf 136351119769646) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 1130500272620437512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867061) (lf 6051207673089068548108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8412490009117514285188) (lf 783715955829489692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094009373) (lf 138553498501216) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 936833944174329870) (lf 15101305037) (lf 15101305037)) (node (lf 8121147449) (lf 9076842997451894620174) (lf 8121147449) (lf 8121147449))))) (node (node (node (node (lf 1138821) (lf 136905708437688) (lf 7674728321559367811092) (lf 1138821)) (node (lf 8486322021408760414342) (lf 107213927809068) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228309023) (lf 9150539909450900865052) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 1130511268542185492) (lf 17114603743) (lf 17114603743))) (node (node (lf 11342520453) (lf 3211535) (lf 8560172052492199690288) (lf 11342520453)) (node (lf 8707655931444491223180) (lf 1144021520621748288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 860233) (lf 1144030864859971668) (lf 860233) (lf 860233)) (node (lf 974951) (lf 1071953478740197424) (lf 974951) (lf 974951))) (node (node (lf 46732801187861) (lf 3195205) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 112160789856286) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449731147) (lf 9371954901322555981888) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 8559919828922833928200) (lf 1957999) (lf 1957999))) (node (node (lf 8117414155484147122316) (lf 3539325) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416639157) (lf 123157516910646) (lf 12416639157) (lf 12416639157)) (node (lf 6510272597) (lf 698140415009931276) (lf 6510272597) (lf 6510272597)) (node (lf 9298276040563618513108) (lf 8560081960708442816524) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1409359877) (lf 139104664527037) (lf 6789194535126662774806) (lf 1409359877)) (node (lf 128105521160357) (lf 136350717468792) (lf 128105521160357) (lf 128105521160357)) (node (lf 4362543153) (lf 9298167906335885885470) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 1130500273559961622) (lf 827427) (lf 827427))) (node (node (lf 1155085) (lf 3408159) (lf 9076861034940148318264) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 1008918479804039244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035209) (lf 7822230229749414133804) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361843598295112) (lf 1130537659237564472) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 30238650327059) (lf 3408207) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702591025317) (lf 14228455508) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 9150593979034708475980) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040960209) (lf 7674674271766769500168) (lf 16040960209) (lf 16040960209))) (node (node (lf 1843357) (lf 12080930868) (lf 1843357) (lf 1843357)) (node (lf 16711688377) (lf 117661166649416) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608356753915930) (lf 1044912087619141644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204444672243) (lf 8781695091172493295628) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 11074183301) (lf 8523849825) (lf 8560036937906308562980) (lf 11074183301)) (node (lf 15772000427) (lf 1135001675037114412) (lf 15772000427) (lf 15772000427)) (node (lf 11953940565911115726917) (lf 954862088324022324) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1990851) (lf 882795697320525860) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980775231620) (lf 3326247) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 1135030264486920288) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 7527091332868290822190) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 1130533262801600592) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985488019) (lf 3539291) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508503) (lf 136350985551916) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704818709) (lf 698134917183275016) (lf 5704818709) (lf 5704818709)) (node (lf 7986913395) (lf 5534662810227242549260) (lf 7986913395) (lf 7986913395))) (node (node (lf 10773348927599370608674) (lf 15033172003) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 2056371) (lf 16912449614) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 738668406630473742) (lf 1810525) (lf 1810525)) (node (lf 9372063017957968363734) (lf 9076536752677232869390) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 9002947946860493013028) (lf 10134560903)) (node (lf 59926403915789) (lf 1116999922186387510) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172895966150788) (lf 1008916278968844360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1062940781927301158) (lf 15638241477) (lf 15638241477))) (node (node (lf 95668115988618) (lf 3211577) (lf 95668115988618) (lf 95668115988618)) (node (lf 864788446912544936) (lf 109961632350236) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 114912724033677) (lf 9371846808334429126708) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484331) (lf 1099008061853302892) (lf 16980484331) (lf 16980484331))) (node (node (lf 237595) (lf 3309933) (lf 237595) (lf 237595)) (node (lf 135801968320663) (lf 105565196386356) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839151127) (lf 1130511267736879112) (lf 5839151127) (lf 5839151127)) (node (lf 112434528969722038816768052) (lf 7231799293808627335180) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10846928735012479320070) (lf 89620667285532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953559213) (lf 139654889193596) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 1062934733740933134) (lf 14832803997) (lf 14832803997)) (node (lf 8121131113) (lf 6124994653782087483412) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 1138823) (lf 2056315) (lf 9076861015148939018260) (lf 1138823)) (node (lf 92919941079177) (lf 109962437656611) (lf 92919941079177) (lf 92919941079177)) (node (lf 8523341855) (lf 92369580572702) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 1130531059751780372) (lf 17114587295) (lf 17114587295))) (node (node (lf 900812293645844612) (lf 3277077) (lf 8707800048277673082928) (lf 900812293645844612)) (node (lf 1433647) (lf 954873085252239432) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 1117015864165466208) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1107982275759226928) (lf 16577798375) (lf 16577798375))) (node (node (lf 12147925139) (lf 3342661) (lf 12147925139) (lf 12147925139)) (node (lf 64325255864341) (lf 123155906297886) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449731087) (lf 918844280381472840) (lf 7449731087) (lf 7449731087)) (node (lf 69826438291503) (lf 7231763262812585050120) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10551960982613777399822) (lf 3506559) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 136902151184567) (lf 109964048269376) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967255) (lf 792718755963994124) (lf 8120967255) (lf 8120967255)) (node (lf 9298262528114529304756) (lf 9076590794773249785868) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2483134469) (lf 1139548160517701820) (lf 9076626829067826954262) (lf 2483134469)) (node (lf 128104984289417) (lf 139649252352126) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953559225) (lf 900814494748966956) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 1130517865746268182) (lf 1892581) (lf 1892581))) (node (node (lf 42334217674757) (lf 3522847) (lf 8707908145663846449220) (lf 42334217674757)) (node (lf 131403519221903) (lf 963886881576763476) (lf 131403519221903) (lf 131403519221903)) (node (lf 127556839309448) (lf 9298023798844391161900) (lf 127556839309448) (lf 127556839309448)) (node (lf 136904835915977) (lf 1044942876092203076) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 47832447049751) (lf 3211601) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322458773) (lf 16912810108) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839151123) (lf 9150548947436481200212) (lf 5839151123) (lf 5839151123)) (node (lf 16040730801) (lf 8707745983091911983112) (lf 16040730801) (lf 16040730801))) (node (node (lf 1335331) (lf 13087801408) (lf 1335331) (lf 1335331)) (node (lf 94905178124558540946620442) (lf 139651399532616) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 1130533258238197772) (lf 2056413) (lf 2056413)) (node (lf 140204444672215) (lf 6051207674188580175886) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 1105927) (lf 8523620417) (lf 8560081973902582349860) (lf 1105927)) (node (lf 8633859947400709554314) (lf 918829992434565166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11953940565911115702276) (lf 963870387090407478) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7315726437) (lf 1044925283906158628) (lf 7315726437) (lf 7315726437))) (node (node (lf 43432789794827) (lf 3457327) (lf 43432789794827) (lf 43432789794827)) (node (lf 167130062790702) (lf 1135043458626453624) (lf 167130062790702) (lf 167130062790702)) (node (lf 44535388872717) (lf 7527136368864564609070) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1107999867945271376) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237141) (lf 3195235) (lf 1237141) (lf 1237141)) (node (lf 93694038668630720082395158) (lf 100067235512366) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 698139315229851656) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 8559928838321111941132) (lf 16443662515) (lf 16443662515))) (node (node (lf 95119098552453) (lf 16644333688) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548349) (lf 136353669906516) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 1130494775464869902) (lf 6510321693) (lf 6510321693)) (node (lf 9372063017957162926262) (lf 8707655914397899292686) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 7231916401692590342182) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 107215269249088) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1468229559387799624) (lf 112161460961356) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 15906676901) (lf 1130537658029604902) (lf 15906676901) (lf 15906676901))) (node (node (lf 1543675923) (lf 3391803) (lf 1543675923) (lf 1543675923)) (node (lf 7717953587) (lf 117658213859356) (lf 7717953587) (lf 7717953587)) (node (lf 130305886822541) (lf 9150593966940080570422) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1108015258960576620) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1302683) (lf 3424627) (lf 1302683) (lf 1302683)) (node (lf 9076626847213796245654) (lf 116560312827956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986667603) (lf 1130531058946473992) (lf 7986667603) (lf 7986667603)) (node (lf 139104664576213) (lf 6493992581253686394892) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88859811120685952352403462) (lf 1144021518205829148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12685058205) (lf 7379472334386467536924) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 1107970730014720014) (lf 1826911) (lf 1826911)) (node (lf 66528306077753) (lf 9002686729286012026900) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1204363) (lf 1007723) (lf 7231862349700968775702) (lf 1204363)) (node (lf 128104984289447) (lf 11275624526) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114341567) (lf 7379481342685233922078) (lf 17114341567) (lf 17114341567)) (node (lf 6510321745) (lf 1130534358286712852) (lf 6510321745) (lf 6510321745))) (node (node (lf 2885804043) (lf 3326231) (lf 8560172056890246201400) (lf 2885804043)) (node (lf 34637904994319) (lf 1117002669690388552) (lf 34637904994319) (lf 34637904994319)) (node (lf 57729259970569) (lf 1144050656069271672) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 936849887965347896) (lf 16577781927) (lf 16577781927))) (node (node (lf 12147990677) (lf 3260743) (lf 12147990677) (lf 12147990677)) (node (lf 93091568025198314593337380) (lf 11544100908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 963880277192065096) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943791) (lf 7231862342004387381256) (lf 16040943791) (lf 16040943791))) (node (node (lf 122606218043535) (lf 10940039198) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288703145) (lf 117660629778496) (lf 106115288703145) (lf 106115288703145)) (node (lf 8120868937) (lf 828739305504964620) (lf 8120868937) (lf 8120868937)) (node (lf 69827109511223) (lf 9002839847275296391180) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 4630814725) (lf 115457101795695841518534718) (lf 9076734915458884042774) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 900814494413422636) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1614019) (lf 963864889532268588) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1071941933532561430) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093899) (lf 3260709) (lf 9076897090125446414440) (lf 112710479093899)) (node (lf 131403384938639) (lf 1144030866671910996) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231115) (lf 7822338316140471222316) (lf 5302231115) (lf 5302231115)) (node (lf 15638241449) (lf 1071964473856475204) (lf 15638241449) (lf 15638241449))) (node (node (lf 84023517546408279781031942) (lf 3277145) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 100067101294636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 9372062999808240975958) (lf 16309215443) (lf 16309215443)) (node (lf 15638077617) (lf 8560226073697495678984) (lf 15638077617) (lf 15638077617))) (node (node (lf 417827) (lf 13691543628) (lf 417827) (lf 417827)) (node (lf 1548443) (lf 123158993305676) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 1098963530625744908) (lf 2056415) (lf 2056415)) (node (lf 136905775308983) (lf 9076473702282449567758) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 73735) (lf 8120967233) (lf 7674674287159932289060) (lf 73735)) (node (lf 24741897609229) (lf 864790095440904244) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111478853765) (lf 1008911880922333248) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 1130500274633703462) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448981879698046982) (lf 3244337) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879702701) (lf 1144052856904466556) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947140) (lf 7822338317239982850094) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1071984265065775208) (lf 1941613) (lf 1941613))) (node (node (lf 1515671) (lf 3211625) (lf 1515671) (lf 1515671)) (node (lf 101717107957927) (lf 11677581358) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 738675560167014408) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 7674512144379207122956) (lf 2007157) (lf 2007157))) (node (node (lf 99517413499013) (lf 17046986878) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389140541) (lf 136353804124246) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 828740405016592398) (lf 8389369933) (lf 8389369933)) (node (lf 66528440393833) (lf 8560172033800502018062) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1188989884648439812) (lf 3227913) (lf 7674728331454972461094) (lf 1188989884648439812)) (node (lf 130303739125901) (lf 963877535526600768) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 1144026466813460556) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 882802294390292528) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 139648446742556) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 7822320312737077985344) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 1130538762775740532) (lf 16980484301) (lf 16980484301))) (node (node (lf 33537050976269) (lf 3277175) (lf 33537050976269) (lf 33537050976269)) (node (lf 35737953558581) (lf 138550545711156) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 1130534357481406472) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028053) (lf 8707601870102859120652) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 100616656707719) (lf 819744752982736926) (lf 100616656707719) (lf 100616656707719)) (node (lf 16980091037) (lf 6715425576528734748700) (lf 16980091037) (lf 16980091037)) (node (lf 6510338079) (lf 738675560972320788) (lf 6510338079) (lf 6510338079)) (node (lf 991289) (lf 7674584206371291693076) (lf 991289) (lf 991289)))))) (node (node (node (node (node (lf 155655) (lf 136905641238713) (lf 7231952420594004721684) (lf 155655)) (node (lf 6715398561535624495238) (lf 963859941058854942) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592287) (lf 7822320292945868685340) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 828747553519894548) (lf 6375989279) (lf 6375989279))) (node (node (lf 11342520455) (lf 3195149) (lf 8707691961886615994416) (lf 11342520455)) (node (lf 130303739076749) (lf 1135012670153392192) (lf 130303739076749) (lf 130303739076749)) (node (lf 663625) (lf 963886879764824148) (lf 663625) (lf 663625)) (node (lf 7986864231) (lf 1130531061630828592) (lf 7986864231) (lf 7986864231))) (node (node (lf 1220629) (lf 3522881) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 100066161770526) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449747535) (lf 9150548936441364922432) (lf 7449747535) (lf 7449747535)) (node (lf 130307497500845) (lf 6493884492663606050824) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478164998020038606860) (lf 3391869) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1405189058262908980) (lf 12214452278) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 135254360342678) (lf 698136016963354636) (lf 135254360342678) (lf 135254360342678)) (node (lf 139104664461525) (lf 6789194529629104635916) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 7158066364012550996100) (lf 2072701) (lf 6494001593950499291158) (lf 7158066364012550996100)) (node (lf 97318121808009) (lf 117660831776854) (lf 97318121808009) (lf 97318121808009)) (node (lf 17114325151) (lf 9371765731446508404766) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 747682760361295894) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3490077) (lf 9002947957855609290808) (lf 11476787339)) (node (lf 61026049777679) (lf 112161125417036) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 7084360466799689891884) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353597059760200) (lf 1130533261190987832) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136348821) (lf 3440973) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573477) (lf 13423149128) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432137) (lf 9150593976835685220424) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452463) (lf 8560081958509419560968) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1843359) (lf 13087637548) (lf 1843359) (lf 1843359)) (node (lf 16711622837) (lf 112163608428616) (lf 16711622837) (lf 16711622837)) (node (lf 1549304248956272712) (lf 1130517865075179532) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 69826975031351) (lf 8560226075896518934540) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10000375941) (lf 1148555359906676926) (lf 6789149506826970382372) (lf 10000375941)) (node (lf 3154485291) (lf 1008900885470511148) (lf 3154485291) (lf 3154485291)) (node (lf 42336097181701) (lf 1135002774884286510) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990891) (lf 792723704772952100) (lf 1990891) (lf 1990891))) (node (node (lf 918820095354028164) (lf 3227943) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781505959783715651726) (lf 1117015863829921888) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1053954476615417994) (lf 6715425586424339398702) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835670185) (lf 1044949473161969744) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12282159239) (lf 3440987) (lf 12282159239) (lf 12282159239)) (node (lf 34638441930775) (lf 116559775957036) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704933397) (lf 137997836312584) (lf 5704933397) (lf 5704933397)) (node (lf 130857454665904) (lf 9076842994153359736840) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1351717) (lf 14362001443) (lf 1351717) (lf 1351717)) (node (lf 2056383) (lf 14362001486) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 1130484879860072462) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 8560027918612425900046) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 188423) (lf 3219847) (lf 8560226089090658467876) (lf 188423)) (node (lf 59927477755949) (lf 900827140072210486) (lf 59927477755949) (lf 59927477755949)) (node (lf 7822338331541218279556) (lf 109962437705800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 1130517866820010022) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 3408183) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11879686313) (lf 98966515908636) (lf 11879686313) (lf 11879686313)) (node (lf 112713566560397) (lf 9298023803242437673012) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 1130538761970434152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1515657) (lf 3457387) (lf 1515657) (lf 1515657)) (node (lf 100617327796375) (lf 138550143057966) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653250196) (lf 828747552714588168) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528305913909) (lf 6124994649384040972300) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8412526037914533249156) (lf 878297595318222876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8389107757) (lf 139653010145376) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 1130517865209397262) (lf 16980386013) (lf 16980386013)) (node (lf 8121147497) (lf 8781713106670514438158) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 1204357) (lf 1121531563521933496) (lf 8560172037099036901396) (lf 1204357)) (node (lf 8486322024707295297670) (lf 100066832859171) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341879) (lf 9298113862040845713436) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 936833944576983060) (lf 15101321375) (lf 15101321375))) (node (node (lf 13490004101) (lf 3244303) (lf 8707746005082144538672) (lf 13490004101)) (node (lf 8707709976289488486540) (lf 918844280247222307) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 598025) (lf 1008923975550238806) (lf 598025) (lf 598025)) (node (lf 7986798631) (lf 1130534360165761072) (lf 7986798631) (lf 7986798631))) (node (node (lf 10182836931262867980292) (lf 3227973) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64324987412501) (lf 10603839518) (lf 64324987412501) (lf 64324987412501)) (node (lf 5302214671) (lf 9298276011418640646208) (lf 5302214671) (lf 5302214671)) (node (lf 69826438324303) (lf 8707493781512778776584) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302559) (lf 3359103) (lf 1302559) (lf 1302559)) (node (lf 136901614297269) (lf 136351656640566) (lf 136901614297269) (lf 136901614297269)) (node (lf 5839167561) (lf 738675560435449868) (lf 5839167561) (lf 5839167561)) (node (lf 9298276040563618513076) (lf 8707655913298387664908) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 2483101701) (lf 1139548161054703836) (lf 7231916392896497319958) (lf 2483101701)) (node (lf 128104447385737) (lf 136352529449080) (lf 128104447385737) (lf 128104447385737)) (node (lf 11806208975238779568176) (lf 783720904437121068) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 1130504671606538262) (lf 876647) (lf 876647))) (node (node (lf 24740957888523) (lf 3440927) (lf 9076897063737167347768) (lf 24740957888523)) (node (lf 97318524510375) (lf 1117004870861127756) (lf 97318524510375) (lf 97318524510375)) (node (lf 127557309112516) (lf 9297969755648862617644) (lf 127557309112516) (lf 127557309112516)) (node (lf 16712016103) (lf 1130538758749208632) (lf 16712016103) (lf 16712016103))) (node (node (lf 47830836371475) (lf 3457359) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025301) (lf 14362673238) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 9298167931624653324364) (lf 1728595) (lf 1728595)) (node (lf 16040960177) (lf 8707691939896383438856) (lf 16040960177) (lf 16040960177))) (node (node (lf 15101075613) (lf 12215148598) (lf 15101075613) (lf 15101075613)) (node (lf 16711622825) (lf 123158724870216) (lf 16711622825) (lf 16711622825)) (node (lf 1827037) (lf 1130531059214909452) (lf 1827037) (lf 1827037)) (node (lf 136905775538391) (lf 9003056020057410568204) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 13221666949) (lf 8523849793) (lf 6789194542823244169252) (lf 13221666949)) (node (lf 11745452171) (lf 864786796906020910) (lf 11745452171) (lf 11745452171)) (node (lf 11953868503918762827780) (lf 1008905283852566580) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1990819) (lf 936838887815544859) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453707908) (lf 3375405) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416622125) (lf 1144037461594194016) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551710733) (lf 819750794927980590) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288176133265261412394) (lf 1071971070926241872) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 100615985488007) (lf 3318163) (lf 100615985488007) (lf 100615985488007)) (node (lf 30239992635415) (lf 138550008840236) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852433429) (lf 1130480481410842632) (lf 7852433429) (lf 7852433429)) (node (lf 111830139851395719213236274) (lf 6051171644292049518604) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10773348923200854310916) (lf 15033720928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1400987) (lf 17046683726) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 738675560569667598) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957968363702) (lf 9002758783581515202574) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 9076734923155465437220) (lf 11208302727)) (node (lf 90671650296583557193433100) (lf 1144021519950659638) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839118409) (lf 1117002670025932872) (lf 5839118409) (lf 5839118409)) (node (lf 15638241445) (lf 1130533259983028262) (lf 15638241445) (lf 15638241445))) (node (node (lf 95668115988614) (lf 3277113) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466419) (lf 112160655638556) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 7822338320538517733428) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 1130537662727225452) (lf 15906726093) (lf 15906726093))) (node (node (lf 253979) (lf 3162479) (lf 253979) (lf 253979)) (node (lf 7010591510958326464662) (lf 109963242962996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974935) (lf 936833943771676680) (lf 974935) (lf 974935)) (node (lf 139104933028083) (lf 7674521151578461880332) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10847144912193109418018) (lf 1008895937198424092) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953559197) (lf 774711505353801756) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 1071941932995690510) (lf 16980353229) (lf 16980353229)) (node (lf 991349) (lf 6493929535256949604372) (lf 991349) (lf 991349))))) (node (node (node (node (lf 1204359) (lf 1024123) (lf 6125057705276382412822) (lf 1204359)) (node (lf 128104447402149) (lf 109962438402120) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575607) (lf 1008898686111711262) (lf 12953575607) (lf 12953575607)) (node (lf 1144037465621446814) (lf 1062934734143586324) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 1138699) (lf 3162391) (lf 9076861030542101807152) (lf 1138699)) (node (lf 26941189349415) (lf 963880277192015907) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 1135030262674980960) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1130538758212337712) (lf 15638257831) (lf 15638257831))) (node (node (lf 14295408787) (lf 3162439) (lf 14295408787) (lf 14295408787)) (node (lf 33538661720085) (lf 136350046027806) (lf 33538661720085) (lf 33538661720085)) (node (lf 100949364644900102929465358) (lf 7822338331533634011208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 7231790284410349322248) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86441664369572064459407374) (lf 3244417) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12416639145) (lf 112163071557696) (lf 12416639145) (lf 12416639145)) (node (lf 8120885321) (lf 792710508485935116) (lf 8120885321) (lf 8120885321)) (node (lf 9298276040562678857908) (lf 7231952416195958210572) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4630618117) (lf 9335178535360133824700) (lf 7674728322658879438870) (lf 4630618117)) (node (lf 128105521160329) (lf 139651064332414) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953559217) (lf 918828893258481708) (lf 12953559217) (lf 12953559217)) (node (lf 1925349) (lf 1044920335768289302) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3178789) (lf 9076861041537218084932) (lf 42334217805837)) (node (lf 96218744414351) (lf 1008922875703066708) (lf 96218744414351) (lf 96218744414351)) (node (lf 127557309112456) (lf 7527172396562072010796) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835915945) (lf 1130531062973005892) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10256632915856606773254) (lf 3244369) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6936804533563976614036) (lf 17047027838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 9298122900026426048596) (lf 14430150867) (lf 14430150867)) (node (lf 15906709713) (lf 8781532959386884407304) (lf 15906709713) (lf 15906709713))) (node (node (lf 303139) (lf 13422362659) (lf 303139) (lf 303139)) (node (lf 1564861) (lf 13690847308) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 1071941932861472780) (lf 1810587) (lf 1810587)) (node (lf 140204444672183) (lf 6124994650483552600078) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 1006706695) (lf 8389599329) (lf 9002803831672416895012) (lf 1006706695)) (node (lf 1417261) (lf 918841538044854318) (lf 1417261) (lf 1417261)) (node (lf 117111747322053) (lf 1008906383364194358) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1062939682415673380) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603750407) (lf 3506479) (lf 25840603750407) (lf 25840603750407)) (node (lf 167130062790700) (lf 1144050655733727352) (lf 167130062790700) (lf 167130062790700)) (node (lf 59928820162573) (lf 9371810776238875213870) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1130538760359821392) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659209) (lf 3309923) (lf 10134659209) (lf 10134659209)) (node (lf 93696104730989123407855654) (lf 105564793733166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 1130484879457419272) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 8707502790911056789516) (lf 16577880243) (lf 16577880243))) (node (node (lf 125905692598437) (lf 16644595832) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575925) (lf 138552693194836) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 792718756098211854) (lf 6241820749) (lf 6241820749)) (node (lf 9372058511608756486326) (lf 9076590795872761413646) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 747680011046158471) (lf 3547567) (lf 9076590809066900946982) (lf 747680011046158471)) (node (lf 97318390292621) (lf 954868685058244672) (lf 97318390292621) (lf 97318390292621)) (node (lf 1468220762757857286) (lf 954875282463555660) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 16443547845) (lf 1130538757541249062) (lf 16443547845) (lf 16443547845))) (node (node (lf 3422740499) (lf 3473723) (lf 3422740499) (lf 3422740499)) (node (lf 3691405331) (lf 123155772080156) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132676) (lf 9298167919530025418806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 1130538762238869612) (lf 16980484325) (lf 16980484325))) (node (node (lf 1269907) (lf 3195253) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651826838) (lf 117659824472116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 1062934733338279944) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576181) (lf 6789140486433576091660) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100617059377319) (lf 92369916772382) (lf 100617059377319) (lf 100617059377319)) (node (lf 16980091061) (lf 7527046286976412385308) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 1130538755930636302) (lf 6510338135) (lf 6510338135)) (node (lf 8121131065) (lf 6125057704176870785044) (lf 8121131065) (lf 8121131065))))) (node (node (node (node (lf 1335435) (lf 2072827) (lf 7674584207470803320854) (lf 1335435)) (node (lf 101716168335497) (lf 13087604814) (lf 101716168335497) (lf 101716168335497)) (node (lf 12819292335) (lf 783713201815928862) (lf 12819292335) (lf 12819292335)) (node (lf 794705) (lf 1098963531162615828) (lf 794705) (lf 794705))) (node (node (lf 80396297311661228071944203) (lf 3375389) (lf 8707746009480191049784) (lf 80396297311661228071944203)) (node (lf 61026184060943) (lf 1117002671837872200) (lf 61026184060943) (lf 61026184060943)) (node (lf 7047094345) (lf 1144052855092527228) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365787996326) (lf 1130517868027969592) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 14295474325) (lf 3293511) (lf 14295474325) (lf 14295474325)) (node (lf 93091568025198314593337364) (lf 11678318638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 7896161336625625464904) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718439) (lf 7674584199774221926408) (lf 17114718439) (lf 17114718439))) (node (node (lf 8191210140077751713934) (lf 1376291) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526453) (lf 123158187999296) (lf 12953526453) (lf 12953526453)) (node (lf 8120967241) (lf 1130504670935449612) (lf 8120967241) (lf 8120967241)) (node (lf 66528440148023) (lf 7674728317161321299980) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 9463472261) (lf 140204310388927) (lf 9003056025554968707094) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 918828892922937388) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663171) (lf 819750800967778350) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1130534358420930582) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 3309861) (lf 9076870070726705397868) (lf 112711552835723)) (node (lf 131404458745999) (lf 1008923975214694486) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302214667) (lf 8265060173910305767468) (lf 5302214667) (lf 5302214667)) (node (lf 136904835899561) (lf 1130534361507938372) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12282159251) (lf 3293529) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424645268) (lf 105564659515436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 9298276029010826690656) (lf 14430134419) (lf 14430134419)) (node (lf 130857723298000) (lf 8707800026287440527368) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1351843) (lf 13691805772) (lf 1351843) (lf 1351843)) (node (lf 2056381) (lf 136353133035596) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1130537656284774412) (lf 1826971) (lf 1826971)) (node (lf 140204310421719) (lf 6125057700878335901710) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1543626759) (lf 1729451534465302592) (lf 8560118002699601379364) (lf 1543626759)) (node (lf 59926403964965) (lf 900827139937992756) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907571875973) (lf 1116998271979421760) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 1130504672680280102) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593097067773902854) (lf 3309873) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751783081) (lf 86871887822876) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344237589254090412032012) (lf 963865983540903982) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 1130534363923857512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12416376969) (lf 3228009) (lf 12416376969) (lf 12416376969)) (node (lf 105015777091751) (lf 116559910174766) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 747682759421771784) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329415253) (lf 8559955859918876213260) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 125906229502117) (lf 17047249022) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074925) (lf 138552827412566) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 1130504671069667342) (lf 6241755165) (lf 6241755165)) (node (lf 8121147509) (lf 8560226076996030562318) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 1188989884648439812) (lf 3260681) (lf 8560172046994641551398) (lf 1188989884648439812)) (node (lf 103915728511141) (lf 1008911880586788928) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416069) (lf 117659019165774) (lf 5436416069) (lf 5436416069)) (node (lf 7449944167) (lf 1130511270421233712) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013707411) (lf 3375425) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 11275583518) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 9150485886046581620800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 5239505895649074839560) (lf 16980484269) (lf 16980484269))) (node (node (lf 51129237020685) (lf 3449251) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524279136309) (lf 139650057355316) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068439) (lf 1098963530357309448) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104933028021) (lf 9002749775282748817420) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 127005875314855) (lf 864780749256523806) (lf 127005875314855) (lf 127005875314855)) (node (lf 9298023808193998979228) (lf 7822230220953321111580) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054863) (lf 747682760227078164) (lf 6376054863) (lf 6376054863)) (node (lf 8121032761) (lf 8560027921910960783380) (lf 8121032761) (lf 8121032761)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 136905708437736) (lf 7674674278363839266836) (lf 9518673074317735018500)) (node (lf 8486322024707362447522) (lf 1008895937332641822) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8523358271) (lf 9150485866255372320796) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 1130504671472320532) (lf 8523603999) (lf 8523603999))) (node (node (lf 13490004103) (lf 3244301) (lf 9002839867066505691184) (lf 13490004103)) (node (lf 6936768500368374268044) (lf 1135014321366990912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047094345) (lf 1117009267095699540) (lf 7047094345) (lf 7047094345)) (node (lf 909415) (lf 1062946279485440048) (lf 909415) (lf 909415))) (node (node (lf 29139004465171) (lf 3547567) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579221) (lf 105563719991326) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465167) (lf 9150593972437638709312) (lf 5436465167) (lf 5436465167)) (node (lf 139104127393965) (lf 7231754255613330292744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85837127663780156267462668) (lf 3416479) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1405189058732695606) (lf 116560447045686) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 135254830145686) (lf 698139315498287116) (lf 135254830145686) (lf 135254830145686)) (node (lf 139104664461493) (lf 7231916387398939181068) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1089541) (lf 8389566573) (lf 8781397859094644441110) (lf 1089541)) (node (lf 128104984289445) (lf 123156577935456) (lf 128104984289445) (lf 128104984289445)) (node (lf 9371810785588483047582) (lf 9150449838557864919070) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876645) (lf 1130494776001740822) (lf 876645) (lf 876645))) (node (node (lf 13624270987) (lf 3522845) (lf 9003056044246666379320) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 112163272900684) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455598217) (lf 7379508371979579588652) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757368004680) (lf 1071957876786708536) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7822230220957683957892) (lf 3457357) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 13691584588) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206733) (lf 9298276015816687157320) (lf 15101206733) (lf 15101206733)) (node (lf 1144045712696983726) (lf 8707655911099364409352) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15101075615) (lf 11678277678) (lf 15101075615) (lf 15101075615)) (node (lf 12953526441) (lf 13422411848) (lf 12953526441) (lf 12953526441)) (node (lf 1549304248956256328) (lf 1044912086343442444) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 113039213253971786519593046) (lf 8707800028486463782924) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 11074117765) (lf 9408965512754617893054) (lf 7231871364596804927524) (lf 11074117765)) (node (lf 11745468587) (lf 1116987276527599660) (lf 11745468587) (lf 11745468587)) (node (lf 55531042086981) (lf 864790095776448564) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 1130500274499485732) (lf 1925315) (lf 1925315))) (node (node (lf 918828891447050372) (lf 3260711) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 1117015865977405536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 7379508373079091216430) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 1130531063778312272) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14429642887) (lf 3473755) (lf 14429642887) (lf 14429642887)) (node (lf 31339772698647) (lf 117659287601196) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158293) (lf 90170356359204) (lf 64327135158293) (lf 64327135158293)) (node (lf 129757943038128) (lf 9076861008551869251592) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 29140078338053) (lf 14362632278) (lf 29140078338053) (lf 29140078338053)) (node (lf 1466539) (lf 15033172046) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 698140415144149006) (lf 1663131) (lf 1663131)) (node (lf 140204310192311) (lf 8781388847497343172622) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 319495) (lf 3260675) (lf 8707800041680603316260) (lf 319495)) (node (lf 59926672416781) (lf 963877534855512118) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412634141899923931268) (lf 954873083440300104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 1044926383417786406) (lf 15906709733) (lf 15906709733))) (node (node (lf 86871016292486) (lf 3424567) (lf 86871016292486) (lf 86871016292486)) (node (lf 12953460909) (lf 100066027552796) (lf 12953460909) (lf 12953460909)) (node (lf 130305886871693) (lf 7527172400960118521908) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590572) (lf 1071986464089030764) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 101165137297544) (lf 3195245) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015642742935) (lf 139649654702126) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1130504670667014152) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 6493929530858903093260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8412526040113556504708) (lf 864780749122306076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389107741) (lf 138555109113976) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 1044920335231418382) (lf 14832804045) (lf 14832804045)) (node (lf 66528440295481) (lf 9076861011850404134926) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 1335429) (lf 136905708339384) (lf 9002947938064399990804) (lf 1335429)) (node (lf 97318121824421) (lf 105564391891008) (lf 97318121824421) (lf 97318121824421)) (node (lf 4228243487) (lf 774711505488019486) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 1130517865612050452) (lf 17114587351) (lf 17114587351))) (node (node (lf 110512261111941) (lf 3522835) (lf 8781532981377116962864) (lf 110512261111941)) (node (lf 8707709974640019669132) (lf 918844288233209928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028745) (lf 1117010366607327318) (lf 7047028745) (lf 7047028745)) (node (lf 843815) (lf 1098975076504469552) (lf 843815) (lf 843815))) (node (node (lf 10182981046450943836164) (lf 3260741) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339638464533) (lf 116558836432926) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449862223) (lf 9372062987713613070400) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324271) (lf 9002641686692668473352) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10551816850382935736334) (lf 3383707) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288719529) (lf 138550679928886) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120885333) (lf 747682759690207244) (lf 8120885333) (lf 8120885333)) (node (lf 9298276040563618382004) (lf 8781442889593360089100) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 4630585349) (lf 1139548161054703804) (lf 8781442895090918227990) (lf 4630585349)) (node (lf 101716705222793) (lf 138549740724348) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953575609) (lf 810742502201393196) (lf 12953575609) (lf 12953575609)) (node (lf 843811) (lf 1130511268676403222) (lf 843811) (lf 843811))) (node (node (lf 42333143932939) (lf 3473695) (lf 8560226106682844512324) (lf 42333143932939)) (node (lf 97318524477583) (lf 123158389325902) (lf 97318524477583) (lf 97318524477583)) (node (lf 114362699776136) (lf 7527091331768779194412) (lf 114362699776136) (lf 114362699776136)) (node (lf 15638257865) (lf 936856485035114564) (lf 15638257865) (lf 15638257865))) (node (node (lf 47832446984211) (lf 3539279) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996881045) (lf 15033761888) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 9371954907919625748556) (lf 5839167571) (lf 5839167571)) (node (lf 16040927441) (lf 7674728314962298044424) (lf 16040927441) (lf 16040927441))) (node (node (lf 1843393) (lf 12885426211) (lf 1843393) (lf 1843393)) (node (lf 9150449853405433594024) (lf 136352864600136) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 1810643) (lf 1062926485121359884) (lf 1810643) (lf 1810643)) (node (lf 136905775538359) (lf 9076861010750892507148) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 13221798021) (lf 8523817057) (lf 7231916400593078714404) (lf 13221798021)) (node (lf 15772016811) (lf 900815593925050414) (lf 15772016811) (lf 15772016811)) (node (lf 11953940561512800755716) (lf 1135006073419169844) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8929278100447367282850) (lf 936838890701586468) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3391789) (lf 1171471) (lf 1171471)) (node (lf 1369129474381430828) (lf 1144037463741677664) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 51132727140421) (lf 7896026214343152943150) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040960235) (lf 1130534362313244752) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782210711) (lf 3514795) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 139649520484396) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327672045589) (lf 698136016694919176) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 6493893502061884063756) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348927598900822020) (lf 15033983072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 2056363) (lf 117661971955796) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 738668412469018638) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957968232630) (lf 6789194530728616263694) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 9003056033251550101540) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 900827140743299136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6912925775) (lf 1135017068535447624) (lf 6912925775) (lf 6912925775)) (node (lf 16443613413) (lf 1071947981182058534) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 3309881) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 10469621788) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 9150539922645040398388) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726061) (lf 1108015258624950299) (lf 15906726061) (lf 15906726061))) (node (node (lf 221203) (lf 3285391) (lf 221203) (lf 221203)) (node (lf 9076653869361651925158) (lf 112162266251316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712727) (lf 1130517864806744072) (lf 712727) (lf 712727)) (node (lf 136905641320661) (lf 8559964867118130970636) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10847144907794593103878) (lf 1116999920441557020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16980123837) (lf 92369446354972) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 1130534357884059662) (lf 14832738461) (lf 14832738461)) (node (lf 8121131065) (lf 7674521155976508391444) (lf 8121131065) (lf 8121131065))))) (node (node (node (node (lf 1335431) (lf 1040507) (lf 6493992586751244533782) (lf 1335431)) (node (lf 101716705222823) (lf 109964250382408) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953575599) (lf 7895981169550786134046) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 1130533258775068692) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3211543) (lf 9076870037741356564528) (lf 1006739467)) (node (lf 26941189316623) (lf 963880282359513160) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047028805) (lf 1144037461929738336) (lf 7047028805) (lf 7047028805)) (node (lf 16577847527) (lf 882806692436803640) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339626131) (lf 3211591) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 7896125307828606435400) (lf 1712209) (lf 1712209)) (node (lf 13503516619794991923246) (lf 8559955857719852957704) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546511) (lf 10469269532) (lf 10671546511) (lf 10671546511)) (node (lf 136901614297257) (lf 12885540928) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510256201) (lf 1130500272888872972) (lf 6510256201) (lf 6510256201)) (node (lf 2023543) (lf 8560117989505461846028) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483200005) (lf 2089087) (lf 8560172038198548529174) (lf 2483200005)) (node (lf 6789194545579406164104) (lf 783720904101576748) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953526449) (lf 94569274916908) (lf 12953526449) (lf 12953526449)) (node (lf 1990885) (lf 1130531059885998102) (lf 1990885) (lf 1990885))) (node (node (lf 9887797121270128132100) (lf 3195173) (lf 9076861048134287851600) (lf 9887797121270128132100)) (node (lf 131403384971431) (lf 1008922877850550356) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044949476249731208) (lf 900814488709169196) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712016101) (lf 1062957274601717828) (lf 16712016101) (lf 16712016101))) (node (node (lf 10256777031044682629126) (lf 3178841) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857885867424759972) (lf 95669054717996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 9372081013107238862932) (lf 16309199059) (lf 16309199059)) (node (lf 15906709681) (lf 9002893888271801679880) (lf 15906709681) (lf 15906709681))) (node (node (lf 319523) (lf 13423108168) (lf 319523) (lf 319523)) (node (lf 1548467) (lf 116561923440716) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1071933685383413772) (lf 1827027) (lf 1827027)) (node (lf 136905775440087) (lf 6493929531958414721038) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1543577607) (lf 8389599297) (lf 9076590807967389319204) (lf 1543577607)) (node (lf 26941055131685) (lf 107214061289518) (lf 26941055131685) (lf 26941055131685)) (node (lf 125907840344261) (lf 900825489865244736) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1071946881670430756) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789794823) (lf 3178801) (lf 43432789794823) (lf 43432789794823)) (node (lf 97318524526761) (lf 1144050657881211000) (lf 97318524526761) (lf 97318524526761)) (node (lf 59929625468997) (lf 900815588220796974) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 1062977065811017832) (lf 16040943787) (lf 16040943787))) (node (node (lf 12416376981) (lf 3342691) (lf 12416376981) (lf 12416376981)) (node (lf 93696104730989123407855638) (lf 109962840309806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 698140414741495816) (lf 121510330671253) (lf 121510330671253)) (node (lf 16309182643) (lf 6124985642184786214924) (lf 16309182643) (lf 16309182643))) (node (node (lf 99517145063557) (lf 16912769148) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575917) (lf 139652204838996) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 1130500273023090702) (lf 8389369941) (lf 8389369941)) (node (lf 2039929) (lf 8560117990604973473806) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1122313) (lf 3178761) (lf 7231952430489609371686) (lf 1122313)) (node (lf 95119232770189) (lf 954870336271843392) (lf 95119232770189) (lf 95119232770189)) (node (lf 1468229558850879494) (lf 1117004869049188428) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 16443547813) (lf 828759098861748272) (lf 16443547813) (lf 16443547813))) (node (node (lf 5570224147) (lf 3506491) (lf 5570224147) (lf 5570224147)) (node (lf 12282405043) (lf 136349911810076) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 9298276005921082507318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 1130537662861443182) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269899) (lf 3211639) (lf 1269899) (lf 1269899)) (node (lf 9076653868811560468630) (lf 123157382692916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986733143) (lf 1130533257969762312) (lf 7986733143) (lf 7986733143)) (node (lf 134706483601589) (lf 7674584201973245181964) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 96218610196615) (lf 774708756708950046) (lf 96218610196615) (lf 96218610196615)) (node (lf 12684992669) (lf 9297933718055750565916) (lf 12684992669) (lf 12684992669)) (node (lf 6510338127) (lf 698140415546802196) (lf 6510338127) (lf 6510338127)) (node (lf 991337) (lf 6493992585651732906004) (lf 991337) (lf 991337))))) (node (node (node (node (lf 1597579) (lf 2089211) (lf 8560027923010472411158) (lf 1597579)) (node (lf 128105521160359) (lf 116559507521571) (lf 128105521160359) (lf 128105521160359)) (node (lf 12819292319) (lf 7379508364282998194206) (lf 12819292319) (lf 12819292319)) (node (lf 15101321425) (lf 1130537656821645332) (lf 15101321425) (lf 15101321425))) (node (node (lf 9597722763) (lf 3391773) (lf 8781532985775163473976) (lf 9597722763)) (node (lf 25841409253391) (lf 1135017070347386952) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416009) (lf 7527055302971760164908) (lf 5436416009) (lf 5436416009)) (node (lf 1908841) (lf 1044936279022436408) (lf 1908841) (lf 1908841))) (node (node (lf 12147925125) (lf 3342663) (lf 12147925125) (lf 12147925125)) (node (lf 93091568025196665124454420) (lf 12080971828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12396644407632502292552) (lf 9150539933640156676168) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040911023) (lf 8707601867903835865096) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302685) (lf 1376419) (lf 1302685) (lf 1302685)) (node (lf 136902151184565) (lf 136352327729216) (lf 136902151184565) (lf 136902151184565)) (node (lf 1549291054145634376) (lf 882790748511567884) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 69826975260727) (lf 8560172032700990390284) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 10000343173) (lf 1148555360443678942) (lf 9076861016248450646038) (lf 10000343173)) (node (lf 8560118009301034123400) (lf 918841537910636588) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1728707) (lf 900815594260594734) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1130537656955863062) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 3326245) (lf 9076897092324469669996) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 1008923977362178134) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 9150503889449974857772) (lf 15772262603) (lf 15772262603)) (node (lf 16712016073) (lf 1130537660042870852) (lf 16712016073) (lf 16712016073))) (node (node (lf 14429642899) (lf 3342681) (lf 14429642899) (lf 14429642899)) (node (lf 1499191) (lf 109962706092076) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 9372063005305799114848) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130857723297968) (lf 9002947931467330224136) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1368227) (lf 1335374) (lf 1368227) (lf 1368227)) (node (lf 1564851) (lf 138552156323916) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1107970729880502284) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 6789140487533087719438) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2617368583) (lf 3162371) (lf 8707691955289546227748) (lf 2617368583)) (node (lf 33538393350181) (lf 1008905283517022260) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377247941) (lf 1135012670488936512) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 882796796832153638) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961593105863866925062) (lf 3391797) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879702697) (lf 11275567132) (lf 11879702697) (lf 11879702697)) (node (lf 100344827939109294114947084) (lf 7084369478396991160372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930564993069) (lf 1099005862830047336) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1220745) (lf 3260777) (lf 1220745) (lf 1220745)) (node (lf 101717107859607) (lf 117659421818926) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 1130494775062216712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415221) (lf 8707529812508821061644) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6641602578041397330052) (lf 92369916755996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074909) (lf 139652339056726) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 882790748645785614) (lf 8389369885) (lf 8389369885)) (node (lf 8121147497) (lf 9076734911060837531662) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1188989884648439812) (lf 3293449) (lf 9003056034351061729318) (lf 1188989884648439812)) (node (lf 97318390243469) (lf 1008913531800387648) (lf 97318390243469) (lf 97318390243469)) (node (lf 598085) (lf 136350717116494) (lf 598085) (lf 598085)) (node (lf 7986815079) (lf 936845489918836784) (lf 7986815079) (lf 7986815079))) (node (node (lf 14161207443) (lf 3408193) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 94568603549726) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 9371846814931498893376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 5460866824533992112136) (lf 15906480301) (lf 15906480301))) (node (node (lf 10478020865789331144716) (lf 3187075) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 66524816023607) (lf 105565330604086) (lf 66524816023607) (lf 66524816023607)) (node (lf 135254830145746) (lf 1130537656016338952) (lf 135254830145746) (lf 135254830145746)) (node (lf 136905641205973) (lf 6494001588452941152268) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 127004935774343) (lf 900809546275553310) (lf 127004935774343) (lf 127004935774343)) (node (lf 1564735) (lf 7379562406379015110684) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1130494775867523092) (lf 8523604055) (lf 8523604055)) (node (lf 136905775554793) (lf 8560036929110215540756) (lf 136905775554793) (lf 136905775554793)))))))
set_option maxRecDepth 524288 in
private def p37018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c3608bae8303016c040888111f624fc48f88791302242c03b8e4f1c9a15bc8fd84750b46169483685110a1a15042e6923120c212bc017844f2426150c2a584d920d616ac7fd8f770ffe25040c4898f180e22740c05231825248c291ac2b1228548c63359231087611a4919c04d02cd48c635f922f8d862cc2916c91d129a2584915c7f70d4148a6911807ea44f01fc3409222a44b21dc03f5223910223ec4b186a4a44325344645219923a4864350521f8b7213d290ec6530d4d486e34b87d50c8a1c9a90cc94d12c1485e8bf8958a42b0a640f752138cc2152422845878d8612d22c2c5850b6e161a908c5350b05483e3a786750c9d48360af8ffaa417152c2285209a3f647f409c495188762542903c057240b04e4001807ea40701140c491c2a3cb0d448f25201805a00a47bb51ff88f204dc8fec33d123547ee345857908f147e68ee805b23ef258403f8375929a21fa1b9c373077e0dd28fac03d239947ce33488050d8d47c602e8097000d45d60da9174a3cb06dc8f251ef836e0d240f891970d5147b64218726a3d72314446c979111947a60db81ef23cf469403f51e58d06018c0f851e38e9e20043e84ce5836e03cc1a381f10272231c19ec96f11310cee19e83b7067518460a186110b0525de08e85eb0abd1e9e31887a712a626044bb4ca5a3c633941f28ca4a3c70f6c1ea83d71959325664a885910a6327264acc95109a325a8f0c5b30b5a108442151df8f6a15523cac1bd008e077a3c7c7950c6e1e3a422c3bd076a2112468c97111a1477634086a6a3b719e40f351d9813e030a8ebc74f0f19045e3a786750f1902ee21d867903ce045c0928025017611aa8eac41d06d9474e3268024a3a323ec4b141cd836a00cc13581cca39f027c07251cd813e031a8e5c0fb013e00923e9c74f0f211f3e3e7863f0fa547260df91c78d3608328b0c41722c123e61d9890711f1239e4be88e6a38b1f343e5836b0b01470e04f80c4a38305dc0b880c4a37f14dc3ac51bd922e25d64c08974a377027c07351b98382092401251b788ee46d68c68080a367016c8c851b1869207c28d7c0170c9d46b63478476a15b1fc43fe90aca357019c23c51a987760f3414351a7837e1a6432751a581da21da8c5c4892315468e14b8b5aa34346845bd876116e546863b1876517a922de03e88b7233f260443c519d92ba236e4bc88daa3371a948ccc1ef232f03b44ac519592fe235a8c5d185231601f28c9d17f1261464623b918f80fa463648a918b92fe21da89fc015227d462612382bea30f141c5d35185836e230448a81f10f3a11e28c1c04d08d1460600388b512fe217a8bfc97f122945f62da85c709ed45ee0da81cca2ef20848bb51798cae124c22751778ea217228bac30f0cb200dc0e751738cae125c3535171870a23044bf88e88f131e24418516f8976173c26e40cd8c26109442240c98192002c066516d8bce115427b47c7903e183c3e38842a2d743dc1b082c6a2d305b420780d90325459e35f85250e8d45963c287730c9d20ce40f841b0c16210c34b83ef0bca20cc367915aa2c7182c8af5161848e0b64162515f903e106c422515d8bda20ca8adc81d106220cc3a7866f0c9d4566170873ea2af06f40208677065608a40f25155809a1192432c00710ca218a8a9c81f0f56210c2db8758a2a319ac231514f837e0d7c10f820aa29b19640e6514b837e085c1af820a8aab108487b45538aa615542e451498c2e06c28a3c6950415451634d880ea28706fc34a821b0411450633e86a8a27f006c073513d8bce13ea406c7831019431689888ea9fc718c486286a890d321a449d85a29fb344f47f187fd1fb144f63f487e51fad211e40f884691db25bc476513b887606f40278024a27314d42e44331864a0cc41e844ef8ce213bc23550fb800a000487d4891930222424b6c97f12d944de6f78ded0b9144d6898895aa26719e402784669223253448850fb822243ec2d15131930222da45fc19701d521be43788be815305dc054512f92be44b64b7893aa2570b84892512983a60092893c01b02a1449620b8438a24721c445751218c1e447e40f8844a23b207c10686990d36211a88dc69b041544660df820ca22f0fac1719110824304540908024a22b091c16251138bce1572888c3a70871443e486888792f2221a449c96f112525a64bc8968a21b1d3c3c5510b8bc613da87dd0fb112126564bc8994a21317941fa9107903a20ca496c981121521c6438892c919f261c467510585ba10e2881c911129a22f2880c3eb21c943fe2d190fd921643ee4c08938a1f323844be88a0a1ef207c42050f58d4e43ce485898112b543c60b9817701cd43be12382c0a1db18cc3e650eb90e62622874c6970f99439e0e081c307a14396123828ca1c70ee416050e180d2024c00580e6a1a3100486850df91fe227e4c3889ea1bb07441f8828691bf261c46f50db887a10fc2e450d9937226dc01250d785ee091c1f883d0a1ab05ac2ef8182a1a72e9c06c8b08a1a30bbc1ab49518cea11a2482c8b501db25fc46040eb81d6004c076487590ea2412430c86112a218c2469c97111a5433e07d8024a19b14d42af4985930e2612865c8fd1153263c45448b1929e22c24c6c98f131943261f88288a18f18c4862c95912fe2542439c8731149430e5a580b51779430636c83cd0b91) (ReplayFast.packedGroup 6 0x1a2c0ad886320921a2c029901d1e3a1a3c2b78479122a25fc43b865a9c9f00ac03f48638d16014c0398071203a3c747e1856f249a00ac079886300f51a2e345806d20921a3c82d806b203a0d1c0299278912b1a1c289847690c721dc4bf8895110223ec48f88791302218c23c813708ea18bc06980068d173c74029868b00e601bc8248fc302a61a3c7fd802b23d20a5c1528e4f20a1460e2bc834b24111a2e34586c320b61af635f87fb16611a2e78e905b0d7a1a2a49dc82718dd1a2e80e8053003249b4824869524861b1c3eb893b20d61ffc836834b0d1524ee2b791830b4624ec4b7887d0101490e335866920c2490c835526d8d1e48fa35ed01d1e3a416c2b7801901021fec44088fb123e24fc31585a320da2ebc35e87ff230641aa2b2c347248d06060c08f1d20ca05940ac905b24da024480e85650ade01942549061250248322b2c33f068e1592936d26920b601949368093001e010c01f90611ff649fc3eb927b209215bc34a820b067e49f293fd26d012600fc7fd804320c2003c032856f24fe41241a392818ff649f293fc69504161b1c19f865124c949b6032926ca28f1eec1b94565a09206fc8a345618ac216bc2b2525d80ce497293ec0f30a9604e42d1889b913623ec49f527ba0b60d1c347806524f315bc23c891b12de226409c80f3241947c63dd858491171a4c8f1486d8d1e019c0db8097052e47c4436886b10c623ec4a68981123e2324445847903e604cc06d5277887611a293ad06908f149ce23b927181be223448c526f8b7e16e42bf526d8442412492cc1b70d1e0d1c92c81f0a4d700f4049526982b240728cac1ef05a623068ca88c0a4cf1a5411084a9249d499601c854b01e6114409c890924c725fc44a5127a24e0392930c34703e123be21d804911dd49767269069010706dc041490b9216152c4c089390b4d496e36586e89a771f8469d5259919623ec48f92538ade11e2928c189018948de2b387cea44303cc09c5201831a46ea8dac19701cd450e1579142a30b1904321802486a30d448fd924720d3488448e506780b201fa477c4f308cd13c627884e50b91196e0b0807f00563fea1c3c29323d1083614980e8830341940c09237041a020432d9067070e412402c925124b10e1e401905b010221fc4a688ef110223ec48f86930fae06fc02d83869eef1eac327465b841a196c83587ff246d18ae02d8e4c841b497491b805b24b619443158625041a41247bb905b230a46d4830843b24a61ca439b906920a20a6492881ef24022304214897f11ae0b4a929c05b0462414404092518c56189443f894d119207bc14c9252a36b016c017866100fa49448355185867e0d8c8da901c9eef0de43fd8b31209201dc7bb8236841b06fc8c281bf00b6083292fc42b0705496e92d925d8d2648da92dc05b20ce196c8358081110223ec48f8e4d20da49463a78625110221fc47d894d123e232423c922f0ace15bc9289048a487015c921468b8d1646d292cc73720a148061d7807b004e00ac9008ffb09e6048c23549539302254c3185257837e082a92ac87900f5493e33586c6a48700bc91ed213246b467c03d51b580b615bc8da8478a40b027c07451b5922a246c4bf896f10ee226490251838a82460a8d8c1b700b2020e34691b0810302040008082a30b416c10f8e5186c2082a420c42b071106060c0906500b6210482481b70d1e020443f894d119207bc3948737249e41a2420c18120ca06fc34a88411ca2416c10f83990415394634a81bf230a016c040888110fe23ec4a6891f11de0e1e1c386c104150e1e726906d067e0dac1c3901d085615bc8288475246a450a420d0650d2a06fc0c091851ca246d482d821f04160d841ae872920da21048348839193546d68328695037e016c0c0820d8102220443f88fb129a247c46e91b50416490c10651b59c9a41b41b5901d0ade11e43439252a30b199c3fd905b236a41248c28027005e00ac90090611ff610ec279846b0ab248f28c2c68f036e016c91881ef0fae01f48d98879110221dc4c088fb12fe254c48f918520da1a4c91787490c621c44929c72920d148c602d9230a36b016c8da52518fa20dac80e524f85324142926c1611ff5460e2a4854d20c2460c7fd524b913e22aa8cfd19f121549260179212830306048325235a46a0abc83485131f85491e0db868f03e1453e34a914ea48b21fc4a688dd2481490e10d829320a2490621582d2a47f06dc1a381f1246348c4460418180b606043fd905b247e41248dac1bf0d2a087c1058361236948fe91b86930fae016c040888110fe23ec4a6891f119248bc3a7923d8fda41aa91dc29703dd48be0db868f03e211e419f85670fa106060c0922f246d48e614980eea46f016c8dad06d236a3932918c97f10ee0202917c803245e2eba603c91d244207ba0c0d0670302412403b8c071eef016c3478081110223ec48f84790ade40740db887f129a23240f791ad052622fc7e185131c9f1cc48344c07846e2cc435f8b24830306fc34a8181043e453c105901d06c215bc2c28399191d060602d905b0102220447d891f1c9a41b443f894d11de01dc0c08c071f86393483681bf0ade11e43439069057648d48e39051067e10ac1c3418180b6020444088fb123e393483680770302301e603901c9c9b1a2c2b68478980f1a540df836b0416)) (q (ReplayFast.packedGroup 6 0x15162b78d1a813305649608fb31e9a4ac40c080991f8a15bc0af81651f623efc93d8fbd068b1a3c90640999f66372c6e7804300ca15bc3408a9508f2245c48d833d225a47bc30c861b02be05947d88fbf01e600c491087fd026e21941a285a30132064c2a288b30b5547be2d2859f0fe215048f752c1a562461c0c0527b80da49ea95fc9590d571aac31286a8a57b15644a84c078fce301a95dc61d0b4d4ae6309819ca56f182c31152b5898202a2003c33d000d4ace1e38376a56312140c052af836e4a2443588c8a55b134c22752ab889e189423b52a990be2422953d0f325394a9694e86570072256c4968450a5471a0423b528580be4a12950c68303dd4a7632b86a4a53746b493cd069248d46562159194a4b3134c8bc522f90221d3c407520f8d1e0a5c8ffd18b235947e63388466a3df49dc33a8fc8a3d70cfc3ea51c581be47ac0f7519980c24a6434782972317247c46581eea2df0ac48b5c699041145364498006a23b1ff438b50d180ce48ba346c68d2315430634d91c4a0b701948ff4c078d0647ba4c7c05923d1261e24791f8817706f405d4981884245aa234c68308d12456341891492ff1a0c354497d8d064a6a4bdc687180d25e602c927892e7019c92c4971837e44724b7c8232181259621d919892ab122c93f494d80aa4a124a5c0591f85251e21d920e86a3019c1a8456580ce15924a2c1b522991e2640e8788906720cc8b149438a3645ba0c1c16b0305063e0b6818e832705b40c94829902a20a20e5c1b5039507260da81c8839f06d40e7418582d606120c3c16b030d05fe0b5817e920f0dec868419582da06520c8c16d032107ce0db81f283d706dc0f541ef836e07ba0f6c1b703d920ee40b883a91f7125c82d40f9920e03e2459c9071165229e48388a6910323ec440486b929a21aa49ec94d127924764a6891c8d9b25c4366409d92e20272493c971124d1d364be874c91c325f4470488f930e223a433c98710cd248e4c3892291e7263c47948e3931e238a4a0c96f12f524d64bc8934910b2604442485f92fe217a3a6c9730e991b364b286cc8c63255431845ab929616aa47bc9450b5523d64a385aa91e725042d5488f928616aa1d9c8f70765220e47a83b290cf23cc1d940f9911e03e204ec8830139001e433800690bf217c003486b90d6001a94cc68f00ce4a4e2838476912b018444a524780ce491a315c48d0c55476e0de91daa37f20848df41cd8cbe07328d6c067235921163058844a2bb20748ae51698c0a45a28aac43b22a913be21d84eea2a310ec8a8514b80e6452a081c17502051d66410875884a70704129483f903e20fa421c81f108508260df8208840f06fc10344c5887a13120c5c1710315079e0de81e683cb06f40f241e1837a07820f1c1bd03c508160df820488cb10ec232446b887611aa36cc8230db120c640e8830905f2074417482d903a20b2180c1c3060114fe21f853e83bf06f40ef419d82e6067241ac81d1069119e21d846688c710ec231511b80e6446a8a7c073229d450e03891428f8f10843e340cd903e0332899c43b2265466e03080671f7946662758466a32f0f1c1e0836ea30714d42bf418192c605640c050d78d3641aa836c21901251c5e24b929c8c4f189c38b506b8e9e1f5280ec36323c507c634181b7253207c20c0d01d00ca0602148c06d037e0864157820885170a2c1dc8290929f063407349498b560ecc4a78948a0c3125c949505b80724a4a477c67111dd412620e90d6914b22941d9894f929e23da7fdc19701c93396036821d1ca1232e47d88ca8303258c0af818102ca258a48ac1b722820a648cc4899801603a2234c1b70532466a105d1970d4906067fd81810d02416c105904925423392105c18120b61ff42458ffb0d02258c0df806d25424074079856f230611e4836891512361a6c4bf896f126e22642d192210a8215342a5833f20d6418410586750876010c0488468a54305644b14ce5a03a15bc672529f8d9e193a94ec03922e643cc949529b8fce020c94cd1970d4d446e0df836b2235226e44d8138a52f06fc1b0869b040d39460df8e50a52b258443fc94d10fe0202949c65724154a46017807ea51f437c216528d8d360d848f1528b8aa21142944c1b703e149860db868324c1471e1fa83d0980f06dc44a82a5180d3c7603981bf06d6471a4b1c9631e394a1e47d88810101258e0c084a301020604251888111f6258c94392890c4a1aaa944c6a903014a1e3fb8180a42b06dc90a52858d063f0a941c657250319f4352527f8caa1fac8ee4e518d3639428e8d1d1110149f648a897f10ee0202936c6530d4946968d28078a48721fc168894d11b9255e465863111f6255a906c06319c941962f3855e8303060478e816503023c7482d906500da4124035920d20390606246818092cf26044b35065830211ec832926d20b641940c0847f20c211ec2468f1d24f6490c824527b808608840495279869245c4041526d891a11fc78e9061046a010c049488992fe222292dc2670cba136492d526991820b42926c0ef05260b42921d20d24d146560db9194a41b1a3c033856f19ca4832478c00b23691a2e4c788f10765196e0db8297010246940f541818302419434581650cb548ee07992098a9600e4088465ba0ca196c0c050518a9a168a7e1c1b72475218e3a787ca8cb7) (q (ReplayFast.packedGroup 6 0x15bc09c52f181e6001e0038138a5df09fc0f152cf82b240fc0af9013259e04ec7f3805f0d1e09ec2b7891b067a48841a392aaa5db09ec2b7886990d2246a975d13112b648aa967c6d3120b122c85c46d3890a1cec85b429182be404a09dc13b046642e414890b5092e0a4496790b4852304ec048804302760894838823321721b4c7d780330cb208bc855821921020a4480992bd02aa42fc81f831100c6073c4829260852304ec11790ab046642e43fe822520e2196414891752262256c351413b80d2057c809813b21724ba485a803925d60104838866502ca42ac18781cf1176224c91d92e0a5d701a4049847b259d4ba602184a9012504ee09d92aaa5ab1fdc38b413b82b20a440af90130ffa1c5c85a80690086024c23d86d31f5e00c481f858501e609ec032856f25aa245c48d8a232102219419e82af012a04ea967d2cf2172450c96dd2d52101314e1bc8373068e314a96ac68f02ca05640af90ab207e373c80942918cf61a0c1489080a59f1a0496d51f5a08a2422369c09f23ea42dc3698219044a4204838849d0cb21a0c03486a5208a2562369c09f007a01a4049847b25aa41c432c92cf216a10ec34086a512b245fc822827b210240fc0df82af0da60812967d2d520e201a401e809308f64b3c97590810cf60a4296ac069007a024c23d809f04fe031c0f1863308ae0a4485a92cf210147d604f806925aa42f433e803d25d2024c112907125da42d427591f523860b5c0cf91cea5db125c975c03b0cb21a944ad892d2262113c8bd84c704aa47d2974c09f00d24b5485e867d08f6129c85a92dba5b645fc13d92e182b240fa96dc6571212256447d91dd20261ff40b190aaa5ab0acc07452d385664812967c683253a256c4ac892d01da23ec809816302aa42ac96c903ea583134c59352ab82ca42aa953c87910ee44c407681cf22f607bc94483dd06120914204886724cb23941ab44ff80b2393a27cc4f90b6213fa929c68f00ce0a6428291fea2d700e496a50458d1e019c0769023841a07ba7e5cbdb17c2162c5e94fc78dfe1d027e2c681090e11dc48c917f126a25649604fc185763efe34c91189f670aec8b54fb18ade408a369c0250296039209dc20501ca0cfc0c6813a8a3f4a9c92c4099a08a147c04c847b01221b4c7e3868702b23ecc032856f04f6246c19e806d02be05947d88fbf24420cfc1a592570d363f2a369c09100da11ec34c9257067e057c0ac8fb11f6601942b79221067a246c13d86250d0249947e284a91f8109ee0329252814309ec36980a0a32700d42699192a4e3234444151938a4224cc498892d22fe4aaa887c061112a0a7493850458302141c822505d8d360822823c2ff237d411604c80911651406e127864e8f5315c43d45015a32611da7fcd17f259d3ef62ac846a81430284129451f8a3e05647d98fbd01321a3c8cd847b0ade11e448f88cb0aca4b6a7fac50717893d3632e8097006a099c05b910f089d147e28f809908f606040ac850725ba3d3228fd01b0a3e0594969451fa036026423d818120ba12a428f90470a0e01840ac90150ade11d448b891b11220cf40b2815f208a3fd491d837d2441147e82e901b00be026423d81810a0e4a6448c891b126a0cf404c84a908f606040b28ff90e6e187428f84d10ff6417a82ed01b02ca1fdc3fd905ca58b13448bc501b813211ec96284a920363ef47e0919b0d1e05647d9856f08f2246c89692e08b47152c2d152e182be168c2a58fb0a037026496284a908f6060480d90470a0e01840ac90150ade11d448d912d02be168c2a58ff4a0370264962847b0302406c0ac815f2532246c89692e90ade4b82974cfe90a964aea96ac54b0899406e04c847b03024a6448d833d00be12a47fcc16502b2057c96a901b1ff24b9e2b79220a5cb10841e852c5813211ec9628fbd1f8a1a3c8cd81591f6615bc23c891f1196498496d52e3a25a246a962c181258a141c0ac92dd20294b160b292c4a597179441652c5813211ec0c092cb20ba4a6448d833d00be05640af901f1ffa15bc96252cb8132056423d81812596406494c856f123644b4970c61d0b494b2e23d92df12b24b2a96fd17f25314b762b78bc4a5b705947df52d980c6498296bc8f31139242e48588faa5ab406c1a39058a5a71fec7df52d18bc21572967c95925394b360968864a59711ec93d52c98d9e251a8c9d1930a414b1e32a87f30d4d496601a9258a58719842285275a4ea4a22960c5210d4a131c96052b18086483e3358466a38b0a5c8e251fd8d26200c3634099a562026401e8159241e4b0c7d9856f00ca057c0b28fb11a3a3efc7de83470d1e48848fe8478a587483c9588099007a05640c08d1d0a0e4b0c9528f4ca58b0d1c91052c3a41e08cc0c092b10a0e31927a6c0611e9a4052907d2b102b2483c7d98fc50d0215bc032847922fe25640b2927b1f7d483e9588159030205942838061254a483a960c65108cd4a962b78baaa4f71ff4355520fa032407c34087fd08ee47be90b86aaa04715b48114f4da41e405a6e7c56f2419372e1a3929a99bb152c9524ccd99ba04cc6664d1d844201b40494d1b8b6e188a431c6930ffe218a68bcb7117920e045cb4a9585fa040a04cc09902b2060424292c11e9a3f047d984d30ade345c0af8fb10a9634742f3855d0b7e13da30dc21900da45ba30cc54b1751) (ReplayFast.packedGroup 6 0x3bd477892cf042a002c025925720260cfc478903f01e604d2478c0711dea3bc447892cea60b41c4967c215259d48563449214a48b09f484a90bd01e23d1c7f38055053a49148bf88890a26037c04b93051f5d491692290ab261203c47a38055261721dc03c530981e23d1c013802d005641c48099307845619b4980c32903c949160788f47217a4c047d79245004e00b40179071216a19b49838877010211ec24f8965216d4c1e8bf9305856a2252956c3112559491613e9095217a0a740788f4700aa4914981530181e23d1c13e9095217a0a7402a8029012e4c0c43b88892602037a981c0f100f23d1a980c51321794bf61ba8078a5d3199422751e98d1200a48f452ad8cc6073a8ffc66525591b4e076917f03de09ec14988bf207d09f6369827d1f5e42f40788f470e76464485b50c582460ce235ec4bf0db109f639d827c886f43141c243af80de481215ac0f11e8e0ad42418049216909f60788f47216e127c85e827d0436420434480f11e8e01641139071005a08c485592ff1fce027c1d7807f10ee03b48ce903f00de3fea1d7c0f11e8e0a4c4c7427da16e09f485584850d7a2c921c3c29323fd09f621b90b70da642f40788f4704fa09fc838802d070e42048a192e11fcd0e1e0788f47216e1b4c13e827f20e200b412a90bd00b21a2403f80f11e8e0164016887910ee44c4076917b03924a243318303067e42fc40283ae84fb09f41c380f11e8e009c01681e320e109f6369827d0cd21ae435b882f18ae31b442b8c6e84fb03c47a392fd04fa41c40168387870e4ba48404387a17a03c47a380590d120e1c17552ff8d1201648f4c2a523d14bf601392fba17a03c47a3868725f314148d9494f893242d209ac94f02694a2e94590bea5e703c42468f4684fb09f419381dea3231a1c02d80290a0a464215ac0f11e8e11ec244848305694b8602a92e0a5d342f48a18fe701e23d1c02a873b216e1224970d18f112904ee193813aa5b7121c35252bfa45a11da955d0f30d494806019826122f5473e01c830f039d467603183472511462e33b81e4a26b00ec24081cf226a4772811d19d0d5523ae2d6858291770fc4872486d827e040a148c66d03c5083601d866524160c3c489886f039d03c60ac80f082770a0c0ef40f1a07e03c47f3805d10da3ebc01e856f0b0a083409d908100da347404990b9043a084c340848b215641c423c87fd0cb223aa09dc56f00ba00f409d9095052e1a3c14890b91176247c4658565255522ee2b78479111a11fc15ad0b7216a19ac4b242918d1e122c8c58478841b11ec81f856f1fce017410690b90d0211e448b892d056a42dc25390b511f60a4215ad03f0ade3fd47f3420da07e15bc7f384ab1fea42da078c86d1f5e00f481f806901e2024c23d820d2102018c2b7868f08f2247c46585652156058c80980f320b606348e7829303dd083603480f11f6642f44368faf007a024c23d809f207e04ec77a8ef100ca15bc3438479122e24744968961041a42e425492cf0d2a42d483882090cca00ec22782b5098e031c8e183f705110836034813b0d3e4a743a092f5216903c64368faf207e03c4838820d08f622ec840821d044242ac85c87fd0cb201942b7868108f223ae90b91dc917711ec031809f00d215bc3478479123e232c811420d90da3ebc95587fb041922362b7848508f10836034803d207e03c4838809f111a23ac47488ed226203b44af9201117642e4110908100c608340f548bb917641c2900c069067e0d1c8408d1d1f8242e485e86590cfa1a8a446d071111a0cfc900834721720884840520186f241c4034813b0d3e196411c8fc1217a19f4351895b226222ee8ba8290911b0e14187829081e3027c0348229042608b485590812172018c3419261068e1ff446380ed067a25648b990b5227603c4900813490db40fc4368fe7111a4afc96d80ab02764254838828b0066098459f847f216a4aac021815f06f241c480980f3061e2ce40e4833b117619d444992770a82044296dc21325b54b06332917b2206114295fc069015604ec84a80930086010485a90710516098423f8c32923342dc27c92c0911b40fc048856f0b0a2cb2436c919207e057c80980f30062057c80992ab010e0244046847b0276425404b805d1dea3bc44469071257e42e4967886d21014afe3fe92bf133a217a95fc47b257d4b3e34a866d2093495c10481e52092078a957c67903c9246648c8290a3030f04146491982ca00c481f80f30276425404b805d2156223483880411232024c03692da923342ac81f8213045a420485c83470d064aba446c031036a09841879181039104ee967908100da086409d888d25ea42d424b92f8911b42dc09d92cf21020864036849d092242e497490b482774b3c840861b217a0864036813b1fce018444a8513123222349798faf012e037c1498205067e4b8297cc73b21714bd602184a701254bce09d8fe7259e420430d90bd112a245c496821900da057c809803d01264bcc25584a7217223ec85a52f3a59e420410c806d007a04ec7f3861b217a225448b913102be404c97a92e9217205640b2903f21564bcc8ba833f20e2081416d92f78cf2078a97ad2f525c34b84979c13b1fce4b3c840861b217a225448d833d02be404c07992f2a5eb4b3c840821900da00f4049833f24ae1a5425652f380c2)))) (q (q (ReplayFast.packedGroup 6 0x119c2ab92410cd64694026846701e23d1c2468fe7005204ec840805509c242dc8c79298a4831cbc27d51e98056126490551a5a02603c47a391e9215604ec840802b1fce01549208625234a42dc03c887706ea03b44b08fc3212a04d40788f470e6242e4250927aa64b0c3c0e45241a48242dc8d2d013026a1ccc3979095234a42e2920d01301e23d1c8f490ab027642040158fe700aa04d403c887b06ea236c4b09241212a1cc485c868309421a92920c13b21023f9c14b9240a3d303c47a39013005604ec84091e921721a0c8d29095094613fc43c8375125a258483090b526471a9498cc6510cb2195483890bf009e4c6a981c6792631469609d908101e23d1c0158fe700aa469494252938e5e42da8f4c13523d24a2e3989094a3d33f9c09d908101e23d1c015805500f221dc076868f1f8542f60259306a09308540f2475387a21d4c18048f981e23d1c02a847b2525148e33c804f2091133e32886790cee4a2c85a435f80e60d7c92b44c9809619dc19981e485370124232413b81e23d1c7f391e9212a015409d829b091e48a48388211215642f498f44758cb2480215bc679009e11aa14dc0f11e8e015409a8eef1de642e4361872f042a087c85b9071215600b4215930310f221dc43d887d125a44c48bf88db126a23b495682d505a642fc12b826104be0a6c7d782b7216a12543328451039e113c18284cf099223e428384750a4617d429785aa856f012495e9013061e1fec1c4413b9fce47a484a8135027642e439782b7216d4c861308b1aa60b21345ca42b7856e42ac8a7903f01e23d1c02a850711bb03c47a38489261201f443b917f0ade11d215bc0f11e8e04d434c805508560adc00980090912141c040887910ee21ec43e913122fe236c49a88ed08ee0b4c16a85210c4a0a4c12a84c7040e0cfc1c1830303be41c4900830f1f5e404c0c480ca856f03c47a381350d323bd4778820905260b4c46e83752606009c016930482770adc09d531786ea0d764b086aa856f03c47a3848f04a742f4040413b81e23d1c09a869900aa3bd477890ab04a6081c92b82b9056e00540048073245240fc838813b07a20c84180863703c9094e85580f11e8e04d402a8ef51de20d7c1ae835b207e094c15b83d1262e009c9909071008e013c0258faf216a404c04b849b0cae03cc03e887906ea21944b0862f0d494c8607892291e8d4c5e09d90aaa59b01f41ba8961257f1fdc355413b81e23d1c02a922920e204ec9668faea4531a04247922884a70d7c81f835b06ba04d434c80f11e8e015410480130012123c340825320e248a601686592451094e77a8ef104a64b347d7813b257d4b3634080f11e8e123c354928190ee49468bf827a84a7077c0f183270c6a094c1e840dd88ee11d406e862f259947a609a91e90e6242e28f4cfe701e23d1c8f4848f01e23d1c02a86a91f5e4944838802d00fd49460788f47041e09fc02381e30cf24a4485a51e9826a03c47a38fe700aa21dc8bf848f0d0211dc2838733216d42f61ba896124f524161ba896101e23d1c24787fd23b9143e32286350f2104d609a890524a104d685e8905026a42e428790710cb24a02354c02900aa01f2287d317207e03c47a390bd0d52420402c89050a1e3ebc8f48fe7264221dc076813521724a8414988be8d534c841ba8961120a42f409a90b90cfa4a7435286a9216a194432a87fd009e42fc855832b04220792990c905263f03c40408f46a63b00a403f5317920a03c47a3850f1f5e00a402b807f06ea258443b80ed262e41c40788f4700ae241485e8135217219f435286a9253a194432a87fd216a42fc855804f065607941118211212a4854840531b84460cac0f25319809e49da98bc0f11e8e24142878faf217a04d485c867d0cb21a9402b802923ed4c56014867d2451241609a89048a1f04d485c80f11e8e128c28752fb898e113a95fc27707a1494607892951e8d143e0788f4700b642f409a90b90cfa143c0138049216a46d632b92288a1f03c47a3805b217a143c7f3897b112a420448f891d1102258403f90bd1fce144c09a80f11e8e00b48da90711652083c3a051b5826a42e40788f47005a00bc0159071216a404c33c84eb08d640562ac8955217d143e04f80f11e8e016c85e8135217219f4287802f005642d48099251098e13ac85b85052029143e04f80f11e8e016c85e8135217219f428790b525f642dc27592512026393c43b917f0da609ec840903f00e246d2955c67d0a0a4afa287d0bd026a42e433e8657255604d485c865701e23d1c02d80ab217a19f47778ef300fe21dc8bf847708f2142c2878505261d4be603791b4a48b016c91a427d8cd61294988413581e23d1c24690bd0d0e03c47a3805b04fa425409a90b50cd64914840829924a607bc85b88c9094a0dd4988807d00523eba922c135216a42f434380f11e8e016c922827d1dea3bc4038931720e24c5401692f9216d4c5e02792cea62b19ac25293111f5e42540788f4720e200b403e887922620a2c1309201039230cc331821f217e42ac18790132627013495e53118092259209ad0bd0d0e03c47a3805b248a09f484a8eef1de600bc8d9807d0a16143c282887910ee24b489880ed22fe498c90a8479210204d4838866524024c3e228844f261b175429788f189be249c47a413580e21a540788f4700b6) (ReplayFast.packedGroup 6 0x854840868f056a0a0c0cc898f10ee0a4c076917f05790ad62ab80fd000603c47a38027005a00bc0158029261241c485a90131f5e42ac0de82150876027c15a908112e640fc03790ce920b0a0c2ab813505260aec84088dd8d1e07ba45fc7910f160bdc8e342bd8aca491c23c82bd207d226607e86c30005153e45b9200865f0a4c15ec33f0ace1b5a141c0f100b63d1a07ec0f11e8e016c07e410da52a1aaa07ec10d20e242e40788f47065e009c017802b005242d48098faf0cf203f480a9277056e13ac25a40fda1721a040788f47091e0cbc0148faf01fa0a4c2ab809f12c203a4037854f207d03f62ab80f11e8e0cbc0148faf013e00bc85a843b0056404c01390b9091e1a040869071037a04d407e84791236247c19e88cb11024a84840807110fe009419f80fb240e40fa07ec0f11e8e0cbc0148faf0056404c01790b5004e04348388557026a3bd477880fd00de09de2b7903e81fb027c33c843b037a009407e811303ce0a0c13b83d1057a03a2197c0f11e8e42e42478681033221dc8bf827b065d21fe0388fc0865f42e434080f11e8e123c0cc887722fe11e42b380ed0aae40fc1979081248e4a8419f82930daf065c369c06f224d0cbe2ab8135057622fc2ab419981e201fc7a3410da172000c2ab80cf026a1c2c0788f471dde3bcc0e2802d00b6123c0cc8071210208ec165807f0cb200b443c8877226203b44a281cf25420f74122810c833303c47a390b9091e016c1978faf0a061b4c840826903311b4e0788f4700b6123c28190950006085c85580810cb22412281c02d116e11d2197c0f1038a000c2ab8135013e4b4c11d8327857603a2134c87f1179066685c80f11e8e00b44a2825b04d219640e781350aae033c3858eef1de61a0c105810d8d060164950928905de102407fc2ab11a6220a052c4250c26210a001c1350aae4bcc0788f47000641c4016894d2102016491281350aae2534840868f25e603c47a380590da5000e09a80f11e8e000c2478489252642e2011c02b1c9e467c8304003800604d42ab894d210203c47a380a5217219b4086901300560cbc01180ff06560c9c85f819903c6140c0cd90b5087644ec8dc809f0e620a32281c0f11e8e00ac02c9234833303c47a3802b0aae002c0278199216903fe05290b90cda0794027804701fd06668fa819a81ff3ebc85a81350e5e2462011c32f01e23d1c08690130056029485c866d026a1a442ab894d21021a3c00181bd00b23bd4778800d03ca0c8419583270046237481f40238046006c07f87590c9e1b5c1e882bd033203ba197c0f11e8e0434809802b026a155c4a690810d1e000c281898f05260cbc00d8ffa865f04d42ab894d21021a3c0788f4700b20434809802b00fe21dc8bf84790ace03b4923833f0a06000c191c19702a1066e2a892c2821b029485c866d026a1a4400180f11e8e155c4a6908100b2012c98381e50a060c8c19780fb033621dc086807e8663159c19f9274833703ec09a8557129a420434780f11e8e016477a8ef101da45fc92381ef08f20cfc149856702a206640cd83d10dae47b2052c0f11e8e029419890130096132419490bf03ca195433c90b5005e133a198c0a5026a155c4a690810d1e03c47a38059005601fc43c887701da07bc1498331065642fc32a84cf8fd6261a198c0f11e8e00ac49684cf0006155c44c81e4814b04d42ab894d21021a3c00180f11e8e016477a8ef12156140c4a79013005601fc4c7887910ee0dd4149892d01da45fc4b084cf248e11e419f8567258e42fc198801b014a06640a843319ff6155a052c00b014a0cc40f2494f8006155c0788f47099203ec85f87f30caa261c086c02f005242d47d7809f2275000e09a8557129a420434780f11e8e0164037903f021a42e4247854f119207bc14980eb031a253c001856f20b5253e0788f47091e1a3c02c88dda50201fa2a7c91d04f5140e09a8557129a420481f89732155043609a8557129a4204347806f207e00240788f4700b21a4433681e5060604348558565068e231c47683850fae1b1c23d923e821b002433681e304aa155c037903f03ca0c0c09a8691129a420434780f11e8e01647778ef3261242f41959013217e03cc1d286c70e5e1cc423d90b7212a01fc46e887910ee21ec2818501112203b446d8111021a491c0f782d50a9e151c1ec834d069e0a544a4494d80e23eca2abd1a502c2155a32dc6830ffa45ca2abd0ab129a03c47a38fe700aa155c85a802f00fa21dc076813b210204d44a7903f068e498432d928b2171253e0a991a4929b03c47a38557129d233634588cd04e1155e2ab8faf23a242e413e90b7090a25328e8c0f11e8e128c4a6d31f027642040788f471fce015443b80ed257a42e4341894d23a24a2484a9319248242aa95ec87722fe155c7d7813b21023f9c13e90b7090a4a628e8c37512c204ec84080f11e8e1a0c47cc4a32455155e8d2804d027642047f380f11e8e155c85c868311f24af485f865509461fc435491d10d4d23e609d908101e23d1c2ab90b90d063f9c23d86a910ee03b402a9289248223e48555241827642048d2834702a640fa47cc13b210203c47a38fe70aae42e434186a910ee03b44a5909506ea258499145579fce03c47a380290276420402a868f091a155c25290b7231e23e22abd1a50cd604d4055804d24ee)) (q (ReplayFast.packedGroup 6 0x132c1dd83cd051a171c0ba83c30b6a05dc0b98e871b263a2c722892b04d613f421d8025037e0b0472c8a37054a03bc6ea44cb87760f3414685c702ea16d40bb817309963a1c6c98a591c8a09ac49584fd087600940df89f71cb2073445a868f00ce03b40f7829301de290406c8dd492573914135817502ee28f426a84d91cfe39ec21d8025037e18ec495846694b3364c74385c702ea16d40bb81bd2276009427e8e7b09b226f2521cd8f1b0a363414b8263146d28fe0ba81771485132e26583bb079a0a349a1817502ee28fc13182671b1a06f452c8024a673141c99c4a5984ce05dc0ba82631b1a44ec2da85c709fa363c1e683c321e20afc6c28a59052e1b9452a4a599b1e0f341dd83c30b6a0afc6c28297220e2962521c1e3037a18e40124a3f87760f34146934309964d142da85c709fa43c45214a3d82ea05dc51e8a3f00494d269a484d509a2367a9a4cda309b23aba521c3cd02ea0f0c0bb8173057e28dc4fc8025148227dc9a48a3c93f305cc5218a3f13f24d2606c8ddf09b236129a2c3bb079a0a340ba81770876268c012492b894a129c11d8a08899705d40bb8db1099600940de8e5504c224aa51cc72f1dad24ae1dd83cd051a268a265c3bb079a0a349a18e6b1b621c2c0bb817308763adc01a868f00ce132c72a82610cca45ec49588b4899739ac033868f08763adc01a863902ee05cc0f184cb1dae08b46ba848300fa21dc495c0ed1f8648e2265ce6b00ce1a3c21d8eb7006a35241e6816902e20f0c2408657268a244448e8451089e496423b84790baa132c29785fd111e24ac28a80cf052e0afc4f280b514714d16033868f02ee05cc4649285247307bc91c8deaa68705d40bb81bf004a10ec31c93431b623adc01a93451caa078c10982151aea3b5c24d805b268f1a048da534584c226929a1d34104c626929a0c63908764d0413389a4a683367c6c6865d03c6084c10a8d4b1b5200bc24d805b244d4cfe6da8db10ca60eec1e6828d1b2605d41e181771b1e0b0414c8a3704c6363489d8d9f00ce12042344a3782ea05dc51c8a3700494cf61318d8ca67705dc0ba913b1b3e009c0208d4b09361a944b0837502ee05cc04e80e71b094ce68788d848f1317a41fa878890d315b44348e4ca66f0cac0f05335816a0612999c1f5072a08fa37bc6ed0dee193a998c43f0b01420628d85cf016a06141a19080a65f19c4337855aa65b0fec2f892c3220e1db4991490191ce2402995c8230dab1b542e453298a6a1572993c333257942062e79080a6471bd4375864e8eeb1dd43c3864ea63f18fc3198790a6331bec27e53098b7e16e42c152d385be4b4a983d0af09063cea979c5eb0ef64b0a969c1f505854b0e1fd8830a16f17c485b527587ae0b3493a52bd8cee079a949c6c1101d4a2e21182c78f66183c42142c3858e0f041615275848a09c2930c6fb09e9490629788f2a44b1c848e351f5823a15728e8d1970581471e211911ea34b1794883519f8ece0c72081c53d020546361f79106a287183c8af50ff8ce6078a466c2451199095e12b8318855743fc15551278ce60782891c7b5108543fe45888d4a19f19dc3398834a17f1bac8ad50b98dca176c41450b787f6441a85ac3b104ae0c6a855c72123bd42563608240a10312ec26f50718efa20c282dc20123a940fe3df87c5202b1be4377864ea027074417c83349f670fe47d94ffb8b7213ea7f3c1230abd3f0647388ac9f6717944974faf8cea119a7a3c699040d14e629c8102832b181406c81949e330a1c77ac67303c93bce29a85809ddf12ec28a494f810a0902497c6fd220d246689185148553234c154457581b2181440b87150a2a24ac4978871111e22cc4c881950aea20ea482d10711331b6c26f4883888244cc26e80ab0515155e20b82c4897b0bbc345430b861609ca1c1c3dd0baa02d41a7c10b030d0d360c38343924e228a193c67703c10af626285c8856b01348fc42838096077a13bc1f5057d097e33681e08333016c03380651e31055e02c848d0d1e01fc8c68478826b1994900412f8a96169c8968039121e482a07fc54b007243fc22840fd8cda01040f140f1a55a0c4421b409d80aa01e2001c00301fa027434790810436087c84a8157026902761c192f303320ad42ab828301fa000c06780f11e8e3bbc77980ff207e09dc84a854f026a087c840807f036a21e443b913101da45fc8bd924708ee11e412f8257069e0d34097888310ca12f404e41358aae03c47a3828325e60ad41c18199207e09dc84a854f1f5e027c0e28003026a08dc038832684ef155c07e8003228608c415e9081215621dc076856481ff0e0c0cc82b5026a155c14180fd0006033c3858eef1de601bc15e887910ee44c4076917b039e055c1ee9095228608c4969908121563ebc92381ef060a096c1a180fe82af04d42ab82bd10ee03b44828277202601bc1c192f30332071415a8283000603c47a382cb0a9e3ebc04f80ef02ae050443f8236870709dc80981991132199433190b5262642fa15ed2f3263d09de00180fd057a42ac10f90810d1e4bcc15a828301e23d1c03e887722fe11e40ad8276857b4bcc0cc81c5056a04d42ab828301fa000c0788f47061e01fc43e88ed057a03f409a87310856425215ec37907060cfc43f8731046d06660788f47091a03f40019071045642ac0788f470aae) (q (ReplayFast.packedGroup 6 0x9c6d8845b1caa012c22e8ed7093638546f580550045117675b84831d6e116c72a866d1c2a25ac43c887710fa24b444880ed11da066c775845d110e39ac10a869503c24cdc92b83031d46222e19f925e910f05dc0b9868f129648e222ec66d000a0164735821503c20c0c904445b826a22f41ba805b090601f20e4cdb1004e013c021804d267a39546ba8e15039225ac6d8887910ee44c48bf917b08ea4c9431286631dae3a8c775805b091a18ac61984791de20e542b3888a8393010c6ba804f1caa013470a802708ba116c443887910ee44c48bf917b039211d4992866306063b5c7518eeb100a18ac3c8874f1de1221e23d8080813b132c1dd83cd051a171c2da809d125632ec1338887008613f465e8a430dce32fc25589f91d6532f62da80430b8e13f465d8267197a13647024ca9995233060b28334997b010c13386e7197e27e43978eb293f3197c340848b1981221e1dd83cd051a132c04e892b197632f444384d90dce197c0e6913112b61cbc6b8868109161a92443c92b013a132c1dd83cd051a32ec4fc8267004e381437381cd1172221c05b90f11a9d02de04b80b69c0b171c2da844108fe13f465a49f98996027449583bb079a0a3465d8cbd0b8e16d4702844109b213f44fc4e0588f61b9c6b4865f094a35c43408cc1a5d607324fcc4cb013a24ac1dd83cd051a27e465d4cbd84ce0eec1e6828d0b8e16f42da84fb1ada1354311861d197932fe9a48b409977009c2e385b51a96010c020803f09fa367c99e8d8d1b0e327c6d4872f2692361c6cf8caf8b6a170c2ae854b1975327e4a288bd122241824b4d287122524ae49584cb091a009c02d807d10f224b48988c9f1b1a197c4b44c9f82ea05dc89d804b1b3e361c32e91e892d34cf48bd8d8c9257132c013892b12d22fd4618d0f11bcd2fd602d8653091e489a4b4c05b004e2fd44b48eb3009e394c0e68c2da5fa22f24b4c48312d12fd6329848f0d02488c354492b9256197c90088bd14b30dd44b5c48d010124ae04e82670996009c1dd83cd051a171c0ba85b50b8605dc4b58c2d125644ec025866d03ae08ac27e8a5917ea136474b8e5f00b201e443b80ed01063b043a787ff0aba1e425fac3bb0b6a441c0b88bf5195216d42e18c310216157465d4c3199520f0c1e48e091c0a30c465f878d06fa1d3c1b78cae98631b1424c8cb494b316d42e384fd077605c42e188350ac629646548bf5198232ec3b3810b1c3930b6133809d07760f3414685c70b6a30b439784fb0302135461a4c2d84ce02741dd83cd051a171c0ba85b502ee44ec27e8c3514b31cbc9a4496f885630c24b5c26707760f341468b1b042a0274495c267125525a626c8f4c92571cbc1dd83cd051a171c2da84fb030213545a048f992d62444227474981ce0b12373c6e7009e010c6ad46e79ad20104725409d879a0f0c04e86cba1e20b1204ec92b193e1b2c6ad83bb079a0a34265809d267a05dc0b986e710f6236c8da8a588dcf009c02d80788d971d241dd83cd051a132c495809d0d964cf432f81cd117225a446d86e705aa4cf41dd83cd051a16f41e1911f109a2d3a3a4cc9f07760f3414684cb1256027499e85b50b7a171c2e1896f004e36346a5865f22f622d40768c2d0e92363c02c92148e931b2c6c6865f004e45ec898895b116a06d4007801111f236a434a868710c21d2435d864e91f319f447c4c2d87760f34146817702e64d0c6164c9f87760f3414684cb1256027499e8c9f13ee361414e808b1859327e2da85c70996010c27e83bb079a0a34495809d267a05dc0b98c9f039a22e44b488db24b646d40728ddea36b0a741684c9f808605dc0b98e4b09b2327c14e8a5981ca373204ed33d1cae2c6c32f8db5004e073445e8375122229640218d790b8e16f42da85c302ee05cc04e8dfd81de44da52ccdb5004e3aec26c844f0906022c6bc492b87760f3414685c702ea16d40bb913b09fa24ac75d8db5148713644fcc267168124ae2da85c702ee05d489d84fd0996010401383bb079a0a344fc8a431b3e352c32e892b1b1e082433d8695267636a2521c267163527e6025804102ee05d489d802703ae27e41338a431ad2296472f82990d120164460c2d1118207ba52cc17702ea44ec10a8eb30cfa128c94a926c9487099c0b884d90cba496c64f8bf5195225ac14c8911089e114c0858dfd1aa6085424d8e1093f301040bb81752276009c6cf8d4b0cba24ac6c782151b5219f499d492b82ee05cc14c868900b207bc464837501de02746c244cb87760f341468175078605dc265892b037a071489d8a3f14b200944fc8a4304ce4d046da8d9f1b1e4cfc16082991b5208b43618d4b09062942521c5b50b8e13f41e68171078636c47738eb714860b04735829914aa02d44f24a438d0e00d410982151aea3b5c241805b236927e61dd83cd051a24ac0bb8175037a2694012492b89960eec1e6828d02ea0f0c0bb892b148627e416081bf004a4cf44d249f9a67a05dc0b98a3713f23b9c14e80e51bd527e651b817702e603bc0ba8177147a06fc012843b13f14d0e14e80ef1b094cf69a1933d1b61290e49584cb07760f3414685c702ea0f0c2da817709fa10ec01281bf058227dc51e8a372686290c6d8534384c2099c72a4a3d947a0a7414b8e6e947b171c2de85b50b86374414c913693ef05dc0b980ee9257) (ReplayFast.packedGroup 6 0x2de0d98a970d9602b404e8029016e474c22c8a8d8e5230c222cc6cb151a02dc1dd83cd038a0a1c61a8b4108760eec1e681c5050e06cc3658a97015a05d40bb8459004a1b0c51d445987760f340e2828708b22cfa61ac17502ee282461a8a0b186632bc8be40b783661b2c54b80ad013a02dc547d191151d221675d92291bbd02de02d86cb02ee05d489d8a8d005206cc54b80ad013a01f48c88879110a02dc91582151bf948ae2e386cb0b6a13dc5935229929a397a6fec7290b8e0f342de83c30b6a170c0bb8173058237f2618d1911d75300e2828520951b020443c81b304c21b2c04e8a97015a46445468a8f8e52395a546d191125a00a42e381750b7a16d42e1817722761ca475d844f0c4a46cc28390f1226d113672b8ea7217a3862056c5c702ea05c42da81771b5235c476280290912016c9148c3104c2394c0de913b09ee12c47598c03151a2a3c05680250096384492a892d10ca04242264c319b5235c4762922900b61224014807d10f2221405b8c30a453016c244802902ea05dc0b984d31d6644ec729826100fa153c43d862511b646cc283924d1bcd474e24a91d2a44f1db43ac522391b610ac16a52138e5236d2904c04d1c19474e09a910323fd1b2e85f83cd07861b2c54b89111ae242fc76d81b31b5205dc0b9848d197a03bc6f351b59b1e39bc65e8dd0a31f0b044fb5187805200bc6cf51858cca153a887c38d067142fe395809ca0c300b40148d8c9e9b012c9934ec180b63a5e8c7862a952f122c54b4e1d816a2cda704cd2d1c95381628390f11bbd34be6c68d2d80b648a265fc2cd167d11a60338468997b025c289910e995f11640124a97836605d40bb8a97195e352c6b4913b1ab632ee23a913112b64afa657c7f702192a5e0d987f7152d327e02d8478952f195c0ba81710d021a9c38b895b12c224b489883750102352c6a98035026a11449098d5b0a8235f402589698666049a0e4c6cf234d06ce04e8d9303923a0c0d98e770ffa25a46b080290946020443c8375125a44c44b08a97087639ec555c68122e52a5e3fe8a971cf6195c909865b22e632ec7478e590cf619f4749866f0e9e06fc94f8e8a952f05d40bb913b155639140128659037e1a9c3418e5892d3072474181b31cee1ff404e8a97193e06f40df8e451cb2196434186a712d2256264fc1c91d0606cc73b809d152e327c3fe817502ee009421d8e7b0cae057c0ac8e011c5215bc07f4c9f8086010401f8e7b1c8a08347004a97892e32fc6964361887612ca0d9cc9f03923a0c04e83611a5a056c714817502ee05940b08d611c02015c07981b3004a10ec25989df8ade2a620d9cd931ac200a41e683bb02e206f40d981bf050e396411d84ff13be2a5c5044c9f9b260724741809d06c234b40ad8e29079a05d41dd81710b7a05dc9988025037a06cc0df82871c8a3964019806302ca05846b0823b1c0202044ef8a0901e62a5e43c80ad10c91f4e0ba8177152e2a64012436183923a0c04e8cbd1cb20d84749848b193e32bc65d4361993e009c672869b1ac2128c3e98e7b06c2056c7144d2d88f6125c24e8d2b9cf639fc68cc67113f132f665e84a3092e358465fc0431cf532f63418c9f245632be4ad8961125a0dd465780811ac11f4e72882110102391443c892d2262484c22881cf1d1e1504181866f10021f4a1b0c0570946327c013800f0b7a0f0c027804d1c8a3804727887906ea44c44b081cf062e3a3c65d8e9310021d3c1b089470f9a1b3c88f4cbb8cfe1f943534caf808600fc73d88fb1c0132a68c791fa993f195c32c8e7b009e3912555c04f009a39148ba8e00955305d40bb864b23a527e627484668393364c2e381750b6a05dc0e489f9004a10ec73d89111cfe13dc2698e7f0b7a16d4311861d155527e604e899f0e6a06f41dd83cd050e27e46c94a438ef620c24fcce7f02e216f41e185b50e521b04311911f0c3a27b45228acd158a02d44248aa90df62b224b4c1bf1cb2019c347817502e603b48bf827b08f238a42b38151067e491a265c17502ee46120e4c09d0e6a072473d89691ac212640078011013a364c73f917d09a6132c39489f91d1639fc1dd85bd078616d435f8623223e18746978d2b1072212474990bf1a5927e673f85bd0b6a188c30e8d18899725a40e489f9095e132a4fcc3cd078605dc0b986910d2a0b040774969813a07244b4496b8c7a1c224b4ce7b007e38046c985b50b86152c2ae87351cfe45f42698bb692231cd404e41c9813a07246c944cb9cfe358424491871ba907260e480431ac211ec2528e7f232209a63948e8a8393010c6b087351cfe127c73f85bd0b6a18743118bac813b132c04e8e871b2607241348e7a88bb1a5436342698086358424680431ac2013c72282690399072604e8d931d0e132c32e81c904d63914020804b1ac2380424c845b92d247a20e4c5b50b8e110427e809d1b263a1c26c84cb07760f3414681c9009638042208cae839316d42e3844109fa02746c98e8709b2132c01383bb079a0a340e48d611c8a136432e81cd117a2444241844e8393391401f8e0103920c3c0b28e7683930eec1e48ca8813b132c01383bb079a0a342e385b5013a36c40e484fd1d6e116c6ba8041007e4cf472a8e1508ba24ac76484ab193e3b5a495c4d31681117623f8b3e88b743c404e83bb079a0a3426581c91d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x8741098439134a24c41308e531c921204488c42b14dd24361e6817107860b044fb8a3d13ca28dc05a8a54917305dc0ba86e7004a0274056808f092602dc0d983cd07760f0c1438213122222e472f872b05823aec4fb8299121a377a488c72b1cce0f341e182c11db627dc14c8de7121b144c52b48b9879a0f0c39582c113ee28f42408a50910b0274056808f0926367c3958db50e6a1a1c6d484810cae1a944ac917f04f605646c546e7813a02b4047849303660f341dd8171078606f40df82870e561cd416089f7147a28dc52789e314a624c405a84971b51124e3388043094e27e205bc99f07760f34056849300820a1c05b81b30dce00fc44293211b0d22162e185b5007e157402088851262125c2a5808d18cd22161dd8171079230e45f6810b198230ba373c03f008201dc2da85c30dce37ec2ae854b1655124e0ba8177110903be2b78ab2816f02dc85f808e816f02dc0d980ef21e202dc76d81b3079a0f0c1628de7053a02dc76d8da9015a06cc1e683bb13ee08246f384cb0a2601041438e5304c23282077cedb079a0f0c73382c105322c7205bc911011f0274505808f016e1ca476240b7815a02dc0df817502ee124c0778041110b268401240ef811e368c0d980b71416124c34c8209052602b40c084751172236c0774493815a02dc0df8627011e3abc32b8da30366084c0c092012262256c24084598d024a72047c0ad016e06fc31381b30926023c110821308b1147e045802488b311647598e5309a600d4130866522f611f4881844e88b3121c22c86810a3d116665d8e4a811f270424389c1016e282c34c82090526124c38580ad037e189c0f4808f110a1a0403080970a0e49ca047c17702ea02dc0df808f004a124c2e385b5015a189c27b8458811f06cc4e080b70b8e16d405681bf0c4e13dc505894d09260f341dd8041050e023c2699259121a244c49a886f0a4211d451f408f808205c4498808f1865270604e80b70b8e16d405681bf0c4e13dc5058729129a124c75984d31bce141c5da44939416027424987291b51124e05b8a0b143625346c280ad037e05d40bb84930082009428389c0892706fc3138d9f092636140ba8177147600942838a1c947706fc3138d9f007e361c51d8e511b7e19fc66e4a3b807e361c6c683bb0792366419a830f163d286e05680b7037e189c6cf8221043a084c6d48d991b1a022c01d8657092605d40b8868125b6256c496913108a2073c8ba85410606049c6c34a0b8e8a02b405b83cd078605dc0b982210d2a1d2410449319262367a495c39902921eec1b846cb9bce0a5c733462782ea05dc21d8043004902de05b81b3079a0f0c87882bf0c4e363c6c285072345189e1e183cd21e20afc2e3862707761b2c14380b7015a06cc2da8485143613dc5058a3b04c224aa51dce43233637343478507012e0a5c9394a1b890a05d40bb8043004a286c0488a3b151a2a4250dca0914362a361308a3f8a0e3732505ce4b1bbe397c1308507052e32824d4cba515d602d459f408f811e25b656f8b27016a2c6a499c3cd0786463a313d0f10c4d24c61308e4a8c4f0f3404e85c70b6a10ec27b80b703660f0c31346cb816e02b40d9809d0b8e0f340ba83c30b6a05dc0de913b008213dc01290f10c4f0afc31386cb147a1ca44988e671ba2397c243850700c2464a498c68f052e377c23e851f1bcd1b2e52a8a5709a6141c6ef46279b1e3614283829714ad116626989bc85a706f4020802481df0b44169825504c210ac0c08e9b008208a451f40b7a1e2398c6d180ad03660f340ba83bb078605dc15f8de3052e26a44d3802500820a1c0c08261166d02b60d983cd078605dc0b986cb016e116476680ad0582398c07782991bc6144c5ad40ad8d9602dc6b6805b126606cc6d18a97015a0f340ba83bb02ee06fc3138287030209844b6821f1d36282c498802508763abc24191849263016c498804d09063aba505ce9b1c1a30b4992496d830209840df81750b7a170c0bb8a0b004a25b48a78e510b1238c47698579187525b60c0805b1d361234498c26100fa153c43c866522623abc99292088c4f06cc3658a97015a02dc6b6893308b23b34343805b02ea05dc89d82151d5e120c03e887722fe189c88d827b1c61189e7608ed2816f189c49980b7126225b470284d3267125b605b8627126624c428c81b30d962a5c056809d02ea05dc89d87291862171c2de85b50b8605dc0b9805b0a0a141c72b913704c203bc03e8293248524ce0ba817720c244ec8c349318c4e24c424481b30d96027454b80ad23661a1c909493183662a5c36580ad016e134c498862709122a3404e49318c4e06cc3658a97015a02741e68175077605dc89d828702ee05d489d8489126209845474931996e1b0c61b4627816e06cc54b86cb015a02741e68175077605dc6a584d31ad244ec1438d5b0e52098461a40b7813a06cc54b86cb015a05d40bb80b71a9632bc6ad913b1ad21ca423e803502ee05cc6bc85050d0e32f46018d4f126624c4077892d12da0a4c313844e995f02dc1dd83cd038a0a1c6a581b304c2116461acd790a0a2d0a22cc1b3013a2a5c3658729015902de24681b30d962a5c05680b708b130c62828db488b3016c0ba817708b2363489d91871b3e01f443c892d089e189499c91b288b3016c04e802d00fa21ec49a8c032425) (ReplayFast.packedGroup 6 0x37ac02a807d10f624d40bb813b1b620b4c0248171079a0eec14480cb098e141c2904495807a0312169c5170b6a171c27a8eb7056637ac05b8e55027636c416991c104aa00f46ba849500aa0e1e332803b116e45ea159d0f100e239ac5008e8702e60e1c15980ea870f1a3c03390f100d235d424481731dce14141c380ea940302dc09d8db10a2e0f341dd82cb13d70a24169c5c702e216d40bb80c90186012427a40b7827636c428b85c702ea16d40bb804705a627ac735813b1b620f341e180b71bd6141c5008e87057e468a500c04702e205dc13f80c2816f01a46ba89eb1cd61a3c029848502e6020443b80ed016d27ae0ba817713d628046ba806d227611f475b4a01891227ae4f5805300e201b46f58d750a0e28045944a4188563162500c2151dae1a048db49eb827636c40bb80470a2e16d42e3817505a744ec27a91c0827702ac09d8deb05a627ac5008e6a941712d48994a0182ee05cc038809d055e0392169c2d3093e35d24f5c2d31aea0164014813b1bd601f443b80ed22fe05cc3479247111a11e40f7833f1c72159c14986d285a704ec52a8dea842f05d40bb82d28277141c09d8d750b7a170c10b806b1c72160496e4509890e3b5a10bc13b1aea145c2e385b5015613ec10b8eb709a62ed210bc0ab079a05d41dd817102ee189c89d89eb154a0a3c05a8a408277145c2e385b5015613ec1e683bb02e204ec1468a0082772a3c02a85170b8e16d405584fb02763b9c28482171416145c2e385b5015613ec63984d31d6e44cc23d9190941702ac1e683bb02e20a3c6398bef016a30da10bc20f043639545058ed6827704ec7518a8f0052025c0ba8171093e0374107821b0d52395476b88790cb224b489881cf23fe4ab48ba83031d6e3bac70a804d0ab2049a06ec05522de01cc71c850700f621e443b917f1112037209dca8f005204ec773848925c104ee10b8055019e127c34c82b122964a5c71c8ca902752a4e98d81e50652157a547ce6b093e1aa496f8876951b06dc44480ed03d6036c095885e9403141c5004a5d8c0e064a52ac06921e1294e5288b9d17c221445f24a5194a22e8c42d8be894a3214c4278b9e949f39fc76692151cc528ee71d80ad1cdd28de2828e7e943b123c7414a1b8a0e2302505c4a10cb24c52500caef168602d45da49f9a1862bda4fbcb351666213459149e9962e2c1c4d2c84d163123062e385bd0b6a170c460499d82e205cc0d8493192622cbc394808f00a60eec0b883c302e606c4214843907560e740b0816516622c7c0d9899d0fee36a24cec17115be2674014807910f221ec46d89a5164e1bec4e0c8551665269605a80af05aa21940838e00926316f42da8622918b05cc57e85c7079a16f41e185b50b860b145948b1d01b223066f18505226d18661ce843888eb34bc6d441cd891246420d9c08f0c32353c0388d5d00de355c23a88c5036608ac6b283471a9635844608d7504ce0eec1e6828d07920f0c1b68b3a8367023c30c8d4f00e223040298d751a9635743478d5b039a22d407681b2918b023c0048d610c32353c038847507760f34460828d1aea352c1338d5d00de355c2de85c302e6303c1488d5b039a22d407692470266160461d48c188ea023c30c8d4f00e235743478d4b1ac2014c00488c104c224c46ad822b1aca1ca46ae8d611af20a648ca48c188ea023c30c8d4f00e235746b0805311821ca46bc48c1853249a490a4475811e18646a78d4b08ea0a4c4fb44759a9e01c46b08d7113d208fc6a789e900e23574029868f03de231446d89c11aea230c89884751ab619cc00488c104aa2692460cd4f00e23574029868f118127a60388d5d00a61a3c0f788c511b627046ba800913d127de0b980ea93d324c416849e586da0d1c61e49e3a29a04424e0c26705a126961d081e6929b303c06c8c36926309544a646e78a0e2d6a30cc08f0b7a170c30c8d5d00e6355c2c0856f0dce3fd46b646e7811e18646ae80731aae15bc2de85c30b02352c6b083cd077605cc373829d1af21cac1468d7504ce305c06c8cc28dcf023c30c8d5d00e6355c2de85c30b021b9c498856f1a9635841e683bb051a35d41338b46929b098487f8d5a92630f3406783c30fa71cac16246e7811e01cc6ab856f0b7a170c2c08b5e8c33033c04781e900ea35843478d4b012e014c7e191c5119203b42838513123a25646b68d790c3211e472685671b021a5c3978d7112aa35f480e8d650ff225fa30cc48b0e5e35c228fc7b30afd132e01581611b0d06ce0b980b783de0a4c07540ad8ade055a047c08f015a06cc04e8493012202da0d9c09d015a023c24980b707760f340d9828703a6132c0ea81bd15521b9c379864f045208b410981d102e216f41e183c90b8605cc0ac815f222622e41b68581152627a45008a5d14ca1f4c08581331bed06ce04e80ad011e124c05b81b3008208b4249817502ee22e486c41b3813a02b40478493016e06cc0ba81770c3224c44d189a50a3d18664a681b3015a023c04e84930dce11fc0ba85c302ee436459f803f1262098488986191bf5253604e80ad011e124c6cf8d8d08fe367c0b2815f1b3208346c3490da1a62d5a373c09d015a023c24980b701161b9a45cc47f09163aca442c63b00491b9e04e808f0e6a22140bb81750dce009404e80ad011e124c05b81b307760f0c45c872b121a)) (q (ReplayFast.packedGroup 6 0x12ac6ba805b010638540198eb70a9602dc2e185b50aba19b41dd81e506563a8c0778ef10e9e0426883878a81df1fa443440b78fae1ffc434800281070224764802300f23b5c2558d7500b600cc75b802f08f648f47754079837a00cc75b802302ea16f42da85c302ee01e46ba80831dd6156c2a480b7010e05540128e39266203ba05bc0831dd61fc40198eb70d0202da041c02300f235d434080331d6e455c75187fd010602de38b8e14810702442644079806601dc34f84b3004500ce0448ec9056202247648023094e35d403c8e15006639540bb8175227600a402d84a51dae1a0423d8d4902d205c40b9807f10f221dc076917f193e09ec23b85fd0ad238e403780731bd639ac04b850d036e491c0f7886505ea0a8c14f80d915ba05f40bd894880f300cc72a804f01123b2401184a71aea00a402d84a51dae11ec0ba817100fe0dd44b089551dd615644b4403381123b2401184a71aea00a40198e15009a02247648023094e35d401484a51dae196403c84cf1dd501e60198e1501123b2401184a71aea129476b865902ea05c42ac8127065a3a8c3fe8986806702247648023094e35d42528ed70cb2016c340847b1a9205a4727898710ee1fc43fe87e522fe3bac7518ef1193e09ec2b392a7251a39aa011c023010600cc6f58069016d00ce0418023006638e403580b6806700cc75b8023001202247648079056635d401680291caa36c433c896480f304ac011808501123b240198eb7042e36c404b81091cd6008c0298d75043601e443b8a8d054a1ccc77340798046014c03c421b81123b240198eb7042e36c404b81091cd6008c0298e87052e086a159c109025239ac2de83c30792170c0b285811d460db42b78347171104ae011812b1aea042473581b700663adc02980891d92085c6d8809702ca057c7518e150ade0d1c97842b1842e36c2095c109004639ac0198eb700a6022476482171b62025c095821b951a4c2a095c17315fa036459441098106008c03680b7891a35d2041c023016e01cc71c80711bd6020c6ba80331d6e014c0448ec902e6085c6d880290d52025c58489b5164a21e40fd886502562e0205bc0831aea00cc75b802301123b2473580b71bd601bc10b8e391b6200a405640b79cd6020c6ba817300663adc011805301123b2434782171b6200a435491b3161221dc06c80ed03dd020e01185bd0b86020a019c023006601b46ba802f00e237ac23f805301123b2403e887722fe225477380b70d0228e205bc023006611fc0368d75005e014c03e887722fe01cc13d8e38806700cc23f8023016e35d40178e871cd635d4083c0530d1e02b471c806f1bd6479c4a540b79cd600cc743847f00460f342de83c30b8601a40358deb057e38e42c082970ade3362019c47f004616f42e180331aea020e0358e390b024a92019c023006639ac017847f00a601fc43b917f004601cc71c85bd0b8615bc13d85810d0231a410d8ed6806700bc23f802300a600cc751807f10f221dc1ba892d01da45fc4b092490106196c7758ef11dae1a4c3a787ff21a100ce23f8033088216d42e1822302c238542ae80558a96319a019c47f00463954332802f00a600240ba817100fe21e4496913108a2482c0e785411c2a0c0c0934023816e3b5c0198eb7092e008c6d880b71dae00cc75b810921e237ac04b8657006a16d42e384fd079a0eec0b882b11aea26a457589b5051e012c0ed8e1516da042c083845100aa4aa2158c10900663adc2da85c7004613f46d883cd077605c42e1803f0082157470a828f0a96301468a80b5197104260198eb7016e3b5c240817502ee4362019c0b71dae05d40bb803309164362019c0231b6205dc0ba913b1caa02dc76b8171008601346ba8e15056211848788deb0946015404b8033036a1aa45758ba910f2042443242b1808635d41e68023077605dc0ba913b051e36c405b8ed702e2128c4d440dd967202d45b74023816e3b5c0448ec9042e3adc32b817102ee03741588023098e0acc061825504fe395401d92e9122621bc8bd42b38562022476482171d6e195c013803d089e49146ba40238562022476482171d6e05c40bb80c5007a01146ba8e1500b6008a10bc049042d0ac60448ec9091e12046ba8eb7007a085e27591c081bb02dc76b80891d9204ec2758eb709020224764813b09d63adc26380b71dae0f341dd81710b7a170c0bb80dd1aea00f40618159051238e42c089df042d037632b802f01ba113a09dc3cd077605c40bb80c50192011c14440dd805e491205bc0891d9202dc8788deb0a261cbc77340b781ba022476480b71aea023c13e8eb709062e9a06ec0890e763b2205bc0b724d61cec04e40b7879a0eec0b88177045a08cc0478289007a030a044c17502ee04ec6d882b31bd60b4c21d804901ba141c05b8089056200940498a9104661422158c08901ba02dc1598deb0a0e0f341e1806d1cd60ac476b87311dce0b24152848519ad0ac606e806b1c7201b47358089016e0acc6f58507090e31946e5822f1d4502261598deb0a0e16f406e82d30b860ac4313806b011238e42c0856f18f90ac61598deb0a0e26fa05bc517027636c405b83cd077627aa06ecd7509120acc6f585070a4202dc72a802d02e646cc34086870d1e3b5c7738e6b04360ac46098c4101a20372290cd75093e02dc72a802d0566) (q (ReplayFast.packedGroup 6 0x11e406d92150ade389209ac6870d1e39ba095c12b147a2372084c075004609a401181350566037c0848687146e46ca09ac029026a364a159c0230e6a01d2100c4a51a31042623d8483091234aa06fc009011e012406f8e7b09320024047804501be38040238e45009239ec03a8023040204241068e768403037c004808f004e01d40118e590e523a2c97f817d1ba9042610f8e510211037e004808f008e0124013807500460f341e182b30d2a0b4c1008387058a082410f805b08ea132c267807f01be21dc8bf83c8899f3aec9708dde899700240478045004e38649708dc288eb3a9c9708dd881bf22dc06f445b90f221dc898917f08ee1894343917b1cad0e1e004817d011d0b4e03a872900450ace159802300ea1ca4004808f0092397c24180271cde24cc34382d31ba10ace03a80230e6a123401180750e5207a401380091266086c6f192531bd9086e02c81e900fa21dc076917f2532293a100c009011e012439a848309123aba06fc665239d01d606f84a301be01d4011847b11de126475940df81be01d4011817102ee08047298285008e030a100c05b04023acc10d80451c22199422d421b84023acc332802f02e205dc03e838710f2095449692fb01950806011804903ff13cc8e0417d82e646ea0b4c6830d49037e03a8077004605c40bb80df004e00bc01681690a2e05f4279847482fb05c40bb80cb050a133c725416983fe008a06fc077004605c40bb820102d2031404180c301be095414289130436258a06fc4c701be05f20b4c201056602ac011817102ee24b428184cb22f2131c065828502d1140e28b80770046133e25a88ee8997008c0b8817708eb3824196c285018508060248047065a080426382b3125a037c704432d808e01240558255056624b4898894502d2392a159c05b24a908060b880c882d3195c0b4805b0d0201f48d9887706ea45fc4b084790402206440d8d47036a218209ac17102ee04d210dc86f128900fe0b88177007e0312100c5fd0d02195c96d844f09764c3a0ffd1c102fb13b42798eae826b009c017802d1cf63914279812d850a032a06dc08f00e201bc51d4075811e01d4037807100a6036c0148da91b16363c2478681247e132c6cc40db811e01d4038806f01b6399c0568e3481b7023c029848f259901d601180db0ce6023c0298075091e1a040968073026a00a403e91b310ee45fc0be827b1b8d05f604780730046141c289817b1c621cac71d417b8d0209ea09ac681091e362c9408080825b123c0478053004604b40148d931b0a363c4bd91991b6a1cac6d1412d811e123c02980170032008c2e385bd0b6a170c03e887706ea03b44b0812d1baa374490a91370d9e3b046f986970c9e1d3c35587eb1be104b62478681011e014c03e887722fe03b48d98023112a141c0bd8681091e46cc2838023250a46d43958e6281bf195c2274075811e014c7418da91bce00a4246807d10ee03b403a8e3500e6399c347894a80eb008c7418de71b52023c2468cbd1db61b3c029802900fa21dc8bf80db0ce6006403b812923f601d47718699234e1d3c76f80df05261cac10d8ec50e4e084428387ab1d3e1fbc5e440df8046123465e8edb00a600a403e88771112025c06f850702f9036e0478053079a0f0c0b991a920c2123403e887910ee45fc09a8293057e080403981f701b63a0c7298da91bce38d40da854f04c2025c4328625181e04b423c40db811e014c830807d10ee22248bf868108f234b46e68d8d1c46025c06d812d0266283442f4135811e0acc0299061091a01f443b917f026a1a048d981ff1a5a0f220ffc07700461cac6968a3f12c504d60478077047607fc039805320c2008c246807d10ee45fc43c9131002e3a0c7298da91bce38d409a854f197a47ec75986631db63b8c9648ede8567123483082b3011e014c03e887722fe2c741e49061065a46a4047805302e611d42818261129a379a1e4cdcd112a395a196ca1d1baa3a0c745867d05a7144c8d942b384360ac639580228437086c46242a389d244ca10dc0230e5624c210bce63052e378a0bec72b1d8905ee745872b1cfd04ae8da8e58816f011c05b4109878616f4394911f1d16453c71481b50d2a06fc33383c90b863a4c08486851072162474787590af21d2c33187d90f4e2b0c364864e82133a4c8a78e290b7a170c40287291d16160c2b888391a75041e0278032816f19cc14281e2813b05c40bb808f007e4702044c4ad0125020e27691c080f30a942898ccd183900fe37f80c280670a0487f40238046022476480831aea12ac76b868100663adc03c8e550cca11ec01f8909125a45fc4ad827b23ba38e43fe815d1d4500fe01180891d92020c6ba84ab1dae00cc75b80791caa199401d847b02ea05c4228920b0a82385401f812702c60c0c75187fd2269020e02d80331d6e01e472a803b004611ec03f802300ee00cc2598eb700f23954332803b08f60eec2da887910ee24b48bf924908a218ac77585411de219a43a787ff021101e60448ec900f20024023809d00460104019873b096501e60198eb7004611ec0448ec900f23b5c2558d75005e016c04180b70992089c10a810700fd02de0448ec9004601e476b84ab1aea016c0198eb7005e11ec70a80b7044e085472781079d0e39ac43b810701da221a05bc02308f601e476b80891d92) (ReplayFast.packedGroup 6 0x253c8e44c318d820b94617c1d1047125de29a897685430ec41508354985b49d460ec8d11145305e29282b698273c7411e4c0f915e22a445888d311fa086a602c5251f8d08260ed91c280e701cc1044c038f160ce25f7c5ad0315286e2f38a1a92e314bc267421f8d9e0a22038cf1d12e201c410f487f90fe25c4039819c88af115c2564a8d878e0ee41e68a8c97db0bec3ac41e3866e0ce402581e295531e044084aa585f20092155d169081e0aaa54bc985105117be2f7818a95231c843a24a0d8f8a2832547c4ad008612d252ac2c114aa0b12546d0e720360f42148c0470521295e361873e94ab01c492b4a4f83a208ea51fc6bf0e8928f62119114947710ec2564a3987a2439c125864e86430fc41904a37a19610b250ec04908d5081603682049437115427a432185120c841e848478c2610944234a0d8f7e193a500c24b0d7927ae300819293c710140c949b58bde26d24efc3f701820a324dac3f7018205840c5497b8e420b6c39f444d85ca0744226833492d3092c36c496590ae34fa4b1c04725dd253609989498c0206424a2c1230ac124d622a85609267193c489893184060dba489c7af0f72193a485c6bf101d242638d871f0c9d13b620b84ec83ff12040ff48dd8956347206dc21301b5020e2438082918b1a0c93648c187c6420245cc48d1d8122de1ee90b4911b121c955488b892e242a05dc04d017504963c18124911319f490e409d8caa0272443c53523e921f62f6931889ff128c27f481b80764b0240cc039241505be02f8fc281f305bc07c474d90321d32366c81b0d9918be16b862e8c4f0f8c313445b87ea116a1e4c3e7079121be01d92e890d3019c46e485f893249220cdc03903351f4e1f290b88f4f19b482446cb80ca47ea364c7e52159082e339820a825b19d409646a9809e4bda343c3ef23491a162f892c281fb08b407e467f89524ac2332c04f23b518be211872503f243ba313c5dd266918762ee928f2669049617b8125221d171e0fa91d48a9f1ebc3dc86f68a8b182c21088428a47178c29386228a431e0c2af45098e420332281c0970062278a276c2e121c610e213bc41d04ed133e25d85d50b55132e2d685b709131e0c7f344758282107c1b6445b8efa20ba226c3c7076e074414443c98bbe06121c3c7b310150cce383915c865b108c39090f685a71814421883f07fe1c2c48c819285670eb440742b18f623dda142c4250c260334421871d1eed087e21292b8843710041668245085a0ecc10bc341054d0836036906c8417011c14281e683ff00bc9a341b39032206c430417d80b24a820bac7f121e904b60268fbc82131a6c92b40db80da1a6c291409d8cfe1f6c353408380ce4aaa01fc20b03dd00b63f886a68047036c01f802d010635b404e8d4f1ac206cc01181750b7a170c0bb8507090a46646ae81bf0436356c0848d6908760124477802500e6355c2c0856f0d8631f2084cd6d090a16f42e18441095e319410f8d65041a354c0a98d570b02151206dc03f005a020c6b6809d1a9e06cc0118d71093a12d428380610d0223bc23b8ff91ad1020e011809d079a0f0c3e980230e6a036c0df8083005a00fc04e8d4f1ac206cc6b882b11af20a740ba81770916144c52b8cd7004a012425940db805a00fc04e8d4f0046357402f80db1ae2122c4bd872b1af1020e01f802d0366008c0048082813b00b401f81b3004602740048083005a00fc04e806f1aae15bc0388d5d0d1e16f42e1858100a635842da8d6d090a494c44683511af2247c48e8d811196258434b92470aca0cfc6b291e30c4635f430e89550fda32346918d710d8a34e204ec02d007e05f40d9403f804607fc04e808700460f342de83c30b8600fc047806d00d201ac15f85810212085c1598e831c5204b495242b3807e023c1e1806d079a01a415f82170212008c365812d010a2c92096c8b9092612740964217810a2c72084c03f011e16f42e1806b0b02008c3948217078601b41e68069057e042472c4217811e01a41e1806d079a0afc51e8b5716be11b45ad420182ca08e201fc023007e07fe004803d011d04d6033897a825b085c73f4127807619948bd41099d1601a46ea8513054a021462040df8dfe0312016c48d0059036e39a802280eb00bc8f3402d8212037c03a817502e2036c014802b005a41846c390bd1b32020443e88ed025a049c18183331b761fd4420412d80ea00b406d80290056361c8c39061217a3664040887d225a008c06f812d1b4615042ac8dbb0fea4aea016c02301be036c016802f026a07fc72541358046037c0b88177065904b6016802f02e205dc10091871c9613b409640db81be008c06d808305a6036c02d80df00ea008c09a821b056601f443b917f07920e1c4608a1b112a3b321c3c05b00fa21e4496802302e205dc8d9845b0d0e095406584c709e64ba475d42b382e609a603891ba8437085405b4135879a0f0c0b982c101d604d48d988c11436086c731412b803246ba06dc02300ea1ca402d807d10fa23b443b917f01da21e4047810901be008c03a86670b8e0f342de83c30b6a170c06d82c502561a5403982690c4a18bc3438db5226e38ec2a780970792219410a904901e6081c181888b089909a602d807d10ee45fc8d9847904d215bc71d42698a2615bc6e340db80b601f443b917f01da023c038806f026a)))) (q (q (ReplayFast.packedGroup 6 0xb3458d47d18c9619043e851379cae44d6925894c831f103c0b6818e9ca31dbc72851278c9618e43c84e9f8bd23a7a12bc16b0216095c72b511182160c6472b429f8eca394a0c7c8a911c61a2c0c7829f06a50d6e1e8835b057d221e33b878c8bd717ac4434ccd8ff6333280dd01b2222193a892c67303cd313662a8c4d06f6316a0ecc3a303b1211e2128171103e0fec423490188022402891c00b0012039a888c12b003e0392887c30107a11c0e38191058ef220ba87ac311061e400a878c3910871438e3aa8300a1bf0bbc1abc40b06ad436e1d68810869f0f7c2ec834e9d3717a42ad4e838cde1e4a712c13d1d0537f63c190c4860b05ac1828e9b030d03061fb80c08f2b0594407440d881a37f2193c75b1ca50a0e19391270f2a19941418e24a1b30fbc76bc4151dad43561778e5292af0fbc521431d87aa0c72469c2fd11a507b60db895703d9434e3cb8806a1731eb485c50d18f5a14ec2bf50c389163c9285fc7ad0f6e405285cc7b70ded42d614a8352a15b22ac840c24507ba219a4efc6ff13bd41b61f08828a0d718cc3398de6a0c3057c0c548d3872e171a153c6150b91075e45588af10ce234c17681d7054d41761bd8a36a0b70754145490186f62402824c1d5047140761d686c1047d394e1ef8e52917f19d445f4e539ca6395a80dc01d002e0392074c01b002a03a27fcc7b3242112f620484bc9feb102417788a49fcf106c75b4e5f87be395c87c8e5e9fc71d5c29e83009faf0eac21c4fc38dfa39244174fc185fe0dba7dfc2ef06353ef683588109f0b006c00680c49eef0fac7604dfd8bfe37f2778c7970b090cce1fc83329dd7437c72b41d383a6022c1204ee7837a06fc11c4ee383aa1e4a76fc7bb101d38367068ac89db708940b34ed7872610e2521c5e91485394e0858e529da703a40ce4e318df620b24c7c48d0d1e263a43ec43b087a38c443e4ecd803a003c06147018bda1c02764c3b904d10ec611c83b1047d0c7e0e2831e9d8b1d3c3e64ec1882e0b748884ebb8db6463275bc3a908713ace17483a71b993abe1f788308e031c04753c77910590e3e20a838f08713a8e3bd88109d3f1dec4164e9b861e0c1c938826c860b0f741824e938e9e4c7c3e64e8b8826181c16e841703ea0e3c74588b1132610e41db83b906de34f41604e8f8d8a08fa745c38f05ba104c3038a5d0322033c0948e8784ee0f1c2e34e8385fa171a12bc89d11421a2c4708256860b2274451868b11a20c121d8c04125790c161d8830504d939fe1448e7b808e39de33681e49cdf0bfc3b791be855b0ab48cb4e6b8f7605242c24e678e6e203a731ce110b7e45b2480c901120d397e085919e920324042164e598efe204272bc3df0bb2042c0c1494d8816253272ac04f255d0c6645088e106310d5e099860106ae3f040c84e53a1f20c72728c77f0c9d392e2e085bb0b0136162ef83e71b0a0f22724c28d0512011c8c54e43803a003c0624e3b887e10ec2ad426f87ae09ba138c3d704e138e63fb8f969c6b105c8824e31803e00440614e298c0e104c0c84a5d88262972712c5e709fa16fc2b14e239afe209c6bb4e19880210b270ac66d0cd20cea708c4552225383653e884d15993826842904d04d63e12134c2c504d20b02702c069237538060fc82c29bfb1e9441d414d85ee1e043b88932829705340a580249bf70fa48924045808a011c19d4df7858a0afc34c92569a770fd48384d078bce44e24b2c9651a0d211e87385f102e242dc42386cf0199341e6a08d3b1a11259668389649be710848914df1866a19dc19c496592ca342a683c84d1a0d37b645883b283c70cdc33981e29bd7264c41d4de7847209040369118983b307413841d783d20dba08fc11f03ad378e04886c3047d377e3da83709bb31afc4084c378e8630dc39e4dd58d821d1a6e8cc1d04d9085e45588af10ce234c10b4d85914e36126e6c41b0871372e407878a9b8f1c7487b4d4b8e32352a6e1c245114936fe2d6855c9b7717042d9855c85af091c16b8288828b051482d4325878e0c941444847903a029406686130d2e211a6dac41705b210e26b6c41b1ad936c637e873e8213161403681089b470f9c86a4d9f8d5a203a6ccc53b0f5a1dc45f64d9382be0cd26c7c1590b09363630791c69b17170c2de85809b0f0bdc1b64d85931620a206fc0df050d36060ac82369afb1e2c19b4d798a7e17226bac15906e1341e4248d069ae31b1411e4d6d85ce10e26b2c06d20b93586036925686b33f041ac4d5d88f61a9a6adc2410472355e03691c89aa701b47df47a38f6a02923cfc79f0f463f8a038c613084a01c26a7c6c11021352e37686bc9a931c2c39e4d478f06048c19d4d3f8d2e1f5269ec7970e1620ea69dc8511a7934e636d882e9a5f0dc40a081b09a571afc25a4d238efa1a1268cc6fd08b507663c081d90675336637f828a850b033438c8284999b1fdc7eb4c2b8dfa42da43fc19f1855211e86d915a83af075c19d407180e221fc4234cc387820a3a660c509036132f637d915c9977051c2c24cb98b5e16fc27e4caf8d821cfa654c2db048e108c390832d14aa1a6c8774ca18b5a3fea646c6ff238531f6411824b07a131661f881dd0f020cda61acc35252517be0348092818303042f74c3d85f60cd261dc771067130e63c086b7102130de36082ea986b1b0417281d11862) (q (ReplayFast.packedGroup 6 0x3de41318b3f01923ea47c58f7904c6197c0f68f970856080423f8f9f08ce119433a85e11f5a20b441383111966477465641ed83da0806021847f1f3d07b60f68f8100da087404941ed9f161a3c0b788c3226245ec01b81ec83973e2c293852922663e7c23f82651f023d4c347816f119224740ac91ab0ade3dba097c72f0366149c0648529030e3c2c3998f8b0e563ea430b8069252e08047c08f9f0cba11fc0e582631ef245e41148f9712e61fec0978f6f02aa3d720e5c47f0192072c7bc8c33103608e42a581ed82c63d720e5cf8b22f208a47cb842b035e32c20d9c48b030e149c064872b03663c3432981ed0e5e1a040e58efd0636018478186990fee1a844ac917f08f209ec72685671e023c4478e836b0e421f3c3ea815b245d072e0c3852701921cac0d98f0d0ca614440e592971e05072e033803e8367149c064872f0e561ccc29481b3039601a4100848b069a3e0c7d086810cae19621a6c6530192122c1a686830cb31a944ac80ed10d21446149926c869b1a041a6450d84c645ea100d13304024bd20e5c1b30a4e03240c381ed0e56122c29380c90a52145c28686590a221a0c18d86a51eaa256c13191310395144632c8f8304c61a0497581ca8a1b149c294850d1f063d547bd831b2266195c7d0431b80be0c6a286c6530d021434352895922fe056413d8f4a8a1b1a04329806106360d36916815904f63d9218dc297007d06ce29485270192061c0f6872b252e0994245868103663dec32987f70d4225648bf827b02b23d8a0d9c6810192145c0da86590d4a256c4ac895f125a44c48bf81b3225a072c1318daf1eaa018495184790a1a144418d803b08a24c34437431b8c2e3e8402184650fee15042d341cb996a2fcc65b81cb22f6049c25d85dd07be00dc1a684dc84cb01b40208213012507b63998f0509161ccc397872b1f1a194c1328f7f252e3d3c03081ed0d321a043fb86a112b245fc23c8e4d0ace3e4c78e8ce506d61c847de87ce83db1a040f6426589161a0c3fb86a112b245fc13d81591ecd07b67b387f7243209ea0c3c52701921cbc39587330a524a340c38f8b1efe3e342518059118a25841ba8d2d00fa3dcc01791331f0d061e94685270e5e1cac39985290a2e12340f6807701922cfc5d38ba515d62c9425d83e3047644cc0ff85dd09ba3e844948bf5114e00ac0c341ed8a52149c395872f091a4a34399862101923e043478fa900ee2cfc5d28aeb164a098c13286df0dca1b8c313823f04762ec444e88a106f244cc8838687105a238c4708f9f07ea2e4c3ad802f16da0b3405688b9120e0c6c17981eca51f19d491c528d8a4e0324397872b0e6614a494687f709460432946cfa91f164a34246928f04223e5c2158b3f174a2e4c372868717614a5e15d926ca51f3e2c7bc8263167d4a3658d8b2504c6120c7bc91331f3d4a1e1cf912aa4eb1a0c35351d78ffe475a01fc683007d063e20283d505de10b40c788fc9bd7181c20891690e2a22c46f5507187ea17948385273805e19742285171a2e2491a938c3110a9a312a936c1a501d549a619f925f81da491a92dc27f0d5146ae34791aa91f3136401a88f924b5440e23f9098a14b00ec88150078302429418bc317200d416623f9058a4b311fc790525588fe3ca278dc47f1e3549363048ef2a493178468d855aa48b47ec93551dd87d2477421c5103a206114a921c5e3243e188a91fc3ef105d48e62f090cca4570eac6ec52299b46492c0c8521385ee0e2c86251d390a62bea4dec6fb1d3d174e1f78cbc8b9b108c87b45cb8ba6474c2e68af1137a1bec74f8af70b96463442d8ae8a4231acc25646f18de21af2905c0d9123148261ef81829b630b9c6d84c31874630c20ffc05b03fd1c0e1fc87029c4b0e54712411f8742047a092c3f3024923561e680230db60eec146421b91aa086a2bac4130ae9314e0948c528d1b019c346461d87c618728cbd1971155351e3dd857e910b0f8c0c2436186c2221425b4ab3874a351a17cc5910b2e2aca089c11305f1480633a846aa3ff17e42fd8b18a33f467c58051fb802600240614a1d89e628728fac2510db147761df83b5066d476e02c8c068037006c00680c6a38f06f48e3420987e20a24104828ca3ab17c441a51d38ba2174c57c49bd8ba6173c576477785f61dda28ec9bd0a3a26e28e7c3d90309471e0e08288808b01148e642f98a7a0be28e2c5cf0b9a2eda6c3c1491b0d3e9e13182611f4d4706899846322aa19d419d51b7a2da2e528dac66b24ed46ce5a78b67059a2e8a192c3f1064946be37a86fb08d546a60de81bf047946963f98986a32706f48c951a3934e0b344d1486d8c76192438442f985f221b24b5c63312d5467e5a9894d16bd1dde3bb91bea3370efc8df5199801600240724a3987e228e2606c5d10ba617346065197913e06128cac6e51b092216442846aa32706fc11b51918ce2118a50ec6711439463e21087bf1f81461e09d808ea30b023c2e44bf787b20f5c1ed8bf6a2fb01040495179808217ba8b7c81f05ee4b9289dc19702cd341633a878a9a0744ec5834d019a0634142cc8d00a2db2d641668b40a29f25345bf5139a2722c8a552d0e7154a0f42617c3a1185d45362cc8bce9afb06f40e18d7ca29701bc03481669afb193431d8d7ca2772bfc1668b009a07164c2c58d02980737c46015139963a) (ReplayFast.packedGroup 6 0xdbc36087e314d50116056805700c601140418d5f1ad6018c10086570902019c4be8d830d0606dc6a281291026207c4ad895912c224b4076917f03de4a2423c92a305260cfc1a085670bfa486c6bd81350a161c446a8895300de481482285311a9a025401a886b08a2113c2ea84cf11ee03e40cd874c810701140568057010605ec0178657130d05ee247805b1cc2301c76186ab091e016c340881f12b203b48bf81ef251211e4149833f0ace486c75e81350dae3782041c7f90159011605687fd015a018c34f823f065e21bc041848f008a05ec014931720cd21be041855911c505ee031869f047e05ec18d881d0ca619546de8eed04fe13cc4b5417b815a018c34f823f065e020c022848f252a49d2022c48f00b60c6c0bd80291b2209fc3328f4d1ce619544aa895922fe18ac73a86971ce222544468dd31cca13ac022417b90de261c14086551e9a39ca041c48f00b6020c6ff87fd262e393a041c7fd091e016c18d869f00c6241c25a817b091e00ac3f38e0f11de497470b8e210ca61a5c0418e1a920f123c18d804f120e00ac3f3827f09d649748e68e211b8a1a5c09a8e1a920f123c02d817a91c719e4027869f00c611ac9818525096921be7368653130d1f9e014802b1b110cbe03180ad00ae357c0338063063619ec24587fd24ba360c34b8d7b026a1aac6a8895901da45fc92381ef065e11e20bdd1f70d5502b60568e990636018c6b387e71d42089c34986911cf23ab40bd88c91037247431547e7815a3a6418d867b00c6359c72e805900ae1a7c247823f0fce3a7495f895912c203b48bf837503de4a641498ddd00de481498e8d9c8fcf123c3f388c50e723a923f3c48f252902b672e80631ace1a3c24187e7015a3a823f3c0631ace120c0de866d0d62208c410864f0427207440f86c30d822a7c5518849153902b63f3929c80af084c02b8e5d015a38b23f3c0590f5325841ba849a815b018c6b382271d42123c34180ad0c5349444ac40ad80c6359c1138ea1091e1a0c410881d12aa3aac05681d10502221c75287d7243902b67a68e07005602b20ccc4d9089d015e109822700c6066431480571cd201648d888c906ea1ea475a802f036601fa3d4c2271cd20b9433283030fd225e202bc21303321f9c31482e500ae123c35540578fce25644af896101da23b41ba91b11c4e015c1a5838509360c0c3328e608c53089c0318d731abe35648f280ed12b2231c4a083490fce1a0c35186290f511b7e3eb91728937126c94841998426089c1e583c506da018c36f831b043a0664410881f11c6206c6b98d5f1b0635ac1a387cd0cae1f5c0f8481b91c621bc40d48e39042207c71b8e411c5e1a043ea87cd0ace1f5c23c9217155521be1a385651042207c46388c9067a0dd4903807f0ace00bc3ea8ec29037208440f8e691cea39843e68657005e1f5c4c346df80c6084c113867b0dbe39a46af8e27091e4a0424780808dbf018c10982270dbe1a5c7728d831c82123c91892d88dbf018c0cc8213044e0f2c1e2836d103e1a7440d83471ab238dc2478e4b0f9e4a5436f481b8b7617042c0881f0f9e1f5c33d928901da25644648375118e23b4319822700c60b9440d886f1187122c6b9486f80c6123c1c281b30606199240dc0630d5635cc1c2807f0606009c0f346df8fae356471b8e3d091e4502109c063047e1ac410942298692207440f87e319e233dc4268cf8842706f41e583c506da018c11f866d0426208c410831b0c9e0f2c1e2836d043a08a4362881b1ace397471686df1d31206e2dd85c10b12206c7138e750ada0d2c533481b843a16ec2e0858910364974720481b903e0d1c5368a6714d61e646c18ec30dbf00bc05642298b7617042c483cb078a0db440f8a6515322a8c3d28ead1cea0d1c720421d88fe12346b54213904620842dd881f0d261f54998864e82f7397475486df2429018e0bd848b00c507b63f287fd1d59065e16888d711b603b44ae88690d461954739417b82b208b41098e6904523a8471b868f02be373c7094063845a084c112822902f63a140cb80ed1d4239a403181591c6d018e411881f00c646741a392150cf607ac10e8edc82f7065c0768229044a084c41183c5103e0f2c0f6815906da05ec341881b104216ec40f85c11c5a4974720858100ce1f5490a86971c79206e031919d23ca07bc90a8ea91d5a0a4c1a6417b842605640cb917f02f6389a36fc0671cb914460338e6483db396c0768e7925b205647154197845208941168959032e3a1493d8e78832f25641148213045a07b47508e6924ba08b41098225045225640f68e690d1e019c772851103de232448e91ab0ace065c34b86de832f39a4347806703de232448e91ab079e0f141608edd026a37a407581970ade38da36fc821078a207c1e587d50cb305641b64511845a3b941098e691046207c14982991dba0d3634b87268637208c41081bd087619e4327421d85261c9a0f6c1ed043a1a0493d929d1d3108764118821037a10ec33c864f0d2e49ec75687e50d5507b60f6927b1d5108063fc8aaa83db1a048a092830d4a194c0f687f91d3107b60f692530ffa3a942498e9c83db1ff472e41cb8396374c2348dee839745fc0769285112a39c20d9ceb5090635ca0c3c6570caa3afa097c5290a4e1ccc395872f0192061c0d98fa91f163c2c0978f530396))) (q (ReplayFast.packedGroup 6 0x314a09ac3c5079e0afc6f48e851cd20a5c0b28e371cd20f141e589e51d4103ee03f8019104620840de831b0c9e19b423f8eb480ff11ec013917c80df11fc2428eb080c7009c1e783bd03be0794339828c80b30594750402d804e17142d9810724b613ea013c027042208540318823104216ec2e0802d1ae6359c34080590ffa1aac4ac917f04f6356403f8d6b087619e418d91a703f207f434d8d7b0afe01ba03fc02700c600b402c82151ae608446b387fd0b66170422084b300fe19dc6bf855b0a92204468f407f80c600b40138215042211042598059041e06f46b38d730ffa358c4118821077a0f1421c842b14de33f48a2864e80df225436b8d5080b3009c10a8063118600b6246927d005a009c10a805906361a6c7728823104210ec33c91a71dba07f40fc867b193e225436585671bd21b5c71b405980b600b401382151d6a00bc03f887722fe21e4496820f04223a147508063104620841de83c5037a12cc42f862b1dc23b9433b869b02f6193a016c48f04a6009c016831b0d36123c108806f1d5900b60ff848f0d0249f464f8567004e15bc717802d008b18ac761402d9042207c34d836b0fa9009e0318045005a357c01381ff1cc1009e18d804f00c600b46af8027008a08ac02d848f00b212d47328fc50a0a39c434b8e7500df1f948f7862a80b300b401380450446396c0318d5f091e0c6c33d83cf078a0164014802b1b2237fc275812d1ce619544aa895922fe327c315827b0ace39d4713869706c60b0436b81ca80b300b401380450446018c6af848f00b60c6c1158821103a22e403e8bf51cea0dd4736869712c213a4738895512d645047398a4f01f500b601383ad00c60114016805912b203b4923833f22fe01ba07cc6dd089501be40f8067091639348d592371b0501660318027005a011402c87d700ae1fac6bf40579042207402b4059808a1aac016806300b235ac022868308f61a8c3298d77054612746b7405980c600b402286830cae01646bf87eb0d4501660228683004e208440e832b0dbe221a016c045004e00b4076895900de011401680ed12b2123c0b48027008a00b4464837501da2564247813500b24c7446289551b7a03e41058eec826b208440e832b110e1f5c4bf40818fe23afa037c821103a0cac44387d7094625fa016c045094601140138821103a01bc19588870fae0204016897e810300bc09a406f80b20114040816912c20dd424d802d80b2009c1118045010200b44b08375263a256490a928502fa0a4c6f08da1013e06cc8f28e2f00de41120d9cebd1046207c1a68ec282d3061c0b4402d8d06016473e802f0cae04d474887a9005904d632b8821103a0cac33b8793110e15043eb845121e649d2040c045004e088c04080ada52a1a0c02c92891042207493f8e910656221c0568801010502b633c8821103a0cac3c9855909fe380a040c045004e08ac0568059242a1a0c944833f103e04d477c808102af21dc1ba917f12c246ac35585670fae1f3a09ac31b0f2e1a7207dc7d7110d03e633c8823103a0cac0e88eed1b7a13cc38440ad808a009c341805925120c6c34b808101071a0c410881d10ee0dd48bf896123561aac35287d70f3a195477d80578656221a022c0270456088c03181bd1d0a35cc73480570106011407d843b009e0c6c33d86971dca0d4471b881b1192252c6f480ad00b203e474b8ee481f3208c410881f0d2e43a4393833f01f103ee013822b1d6a020c02b80631ae60e840178e6900b2208440e8887247a3b8207cc29303d5011604180270456018c6b982231cd201647428edd242a232448e868904f6011471b40ad80de00a40158dad2396384a041c0270456018c03ac48d1ae5015e1d68026808b39a402c8e85079e0f141608edd242a04d44648de906ea01bc98e92051b59009e0318057015a011407c8083047e39a4013880f091a055c75a831b0d2e3b7403a81bd104610ec3db891300c606cc09a8de900de03ec19141b3826a37a4709802b131e0a4c89d86d282af01d40318441005e06cc100906710f224b41098ed90cba055c8f48f4d1c25084e411881d05021c247a684c722d6384a100c063088206cc0178075104617142d9881d04023b64140872d0e120b7c39c8edd09ee4bfc1d78de884033b843308075077a0f2c0ab820102a60ce2100c6db1dc211042e285b30b82079c02580471c26158c6d684fd0626154426c8cec82af00bc02c827f1b5a136491a844e80eb01640318821103e18cc33c8eb5005e06cc347807525120cfc3ea856702ad009e0418045004e0c6c73480630366084c05dc821103e1f2c3e68567067e0802013c0f9008a020c734805900c608fc02b881f0cf6084c34b8edd004e1f3c19f928914b22322013c567091a055c09a8027005e00a40158de91d6a36b4709806f04fe02ec8ec4213808a020c7348063047e02b41e283cb06de3b94174822881071ac40de866d044e03e405680631046208418d864f0106120c1094201a4f246aa041c821103e398434780831d8608043e587cd0ace0cfc10e924720d2327a100ce7d077a0f143628439043a2442041c0831cc103e602280ad00c606f46b982270cda1ac418d8d5f1046208432780f91b06087434780671042207c10087cb06621f32100cd63077a0f14362817b8872244207ccd5f01070f141e587970692) (q (ReplayFast.packedGroup 6 0x5f40b184b081ff3bdc2828c7281f3009c0228075103a31e440f8c7b1432014c6318823104206f4256866d0c9e1acc4248c768103011403a8053004e383c07c8c631b76020463a84af0a92455c70f40f9804e13442698e17016e3622040ce07008a014c01383bd103a0f2c0de8dbb010219dc3368df11c3e12b40be4081904620842dd85c1010215fc710856d0fd228946348c8f017748443274081817615bc0408df90d1e446c6ff40bb9b76208c41085bb0b8203e42c0911b1bfe02ec8d58e13123a258432d40bb90462084349864f017628843ff85491c3d03e65128c690c9e1a4c25640819042207c2b3856f1bf2446c6ff8067010211dc94d891d067e25843ea865b0d26384a040ce0f1046208440f85051c361a5c32787cb142e016635f8a3a808b014c0138821103a207c07f8681010219dc264812b1b761f5c3c983030656011432b91730e2e25644af8e0701da45fc476827b1bf20164710911b1bfe019c0f881ef235646b419f82930ace486c70d871502f6162c64540598d02208c41085bb103e17043cb856d026a15fc5128c91144611cc6ff91a71c361c343cf8384808b020433b8821103a009c2648dbb0f260cac07f868100a6208c2dd85c1037a382c74c80450b0238bc032856f04f625cc512891b1cc2193c19e869b24420d2c7614045810219dc01384c9037a014c02c8e0b02b212cc6b5805b1c9e21dc8bf819b0089020607f868100b2014c01388210b66207440f85c1037a156c0c380f901023afc353895912be45fc476827b1c5e06cc2a68e0b02aa12cc6b5817d0c56327c18183291d86159c74c819b070a18cc8f541b39d7e17042d9855b00a6009c1de83cb18ce12cc0aa8e0b02ba077c74c40f98b8216cc2ad80ff0d020164029802703fe03e40d98c670966058c0f589550fe2256438b917f04f605746fc41eb8d024b5470f41b38a92152c6bf81631c3d03e607f81ff0d02014c07c85490a963aac6bf8e1f0ffa05548b986291c7d03e607f81870b8216cc2ad868100b2014c01383bd103a0f2c6338a1f191212cc02081b302aa0ce40f28c4b0ce603e4755911d1c3d03e634089550fe21d7c4ad89590e2e218449680f91c2d06ce2dd85c10b0232142b78e2d0ffa204464340ff80b2014c01385bb0b66170475a80ff0ab63b842a48c67096606cc0f581550b0238dc2b78c8483d73a8477083bd0796384c0efc3390626312a07fc0591d6a014c01384c9025636ec709854b18ce03fc259412b8cee04aa07fc7d71d6a384c2a581591c6e15bc976862501fd072e2b690fb01dd06ce2a4866100a616ec40e85c102c6384c40c890f112644b40ae85811c6e15bc2d1923b0ec634d20b4cc9502d1066e8bf80ed1046208440f8a1718e2193c34d86971cc23af48d6871510d105f66378c670ece31220bac65702ea066a0b4c16918c105ee6388529192d05a662d884b18bd04d6033897c81f7012c980407f8fbe1f64770405981f604d402c86bf0b7617043cb857f00a6009c2b6862b122e246c496912d02d201fc3ee885f20a23a6485e8e0a80ff009c02c81350b7603ec2e087970afe1afc336812b0ada05a43158917125a014c75f8eab00fe42f42a58e1e82d31fa4647407fa4e61cd403f413581f61afc0298135104216ec40f85c11d861a4c86080bb1cc104d63368027104620840de81350d262684327413581f617042d9866d0256156c0de8efb0a921abc41188210c9e1fb455c407f8b8216cc2ad85bb0afe3bb475c807f000504ae0138821103a13246dd878a81f7009c33680531046208440e881f037a01ae6388a1718de193c42486ad18d9016639a806b00b235da035c66d004e208c1e78821077a16ec1e283cb0b820104255872f22f2024c0358265059204ac39d86930d5a16241bb8165087205a472d8e95045239e203fc5490fba15b469940599ad619743368053004e208c41085b3103a207c0de873b0e5e358c6bd88f91a9a39ec02c8d830d26193c03f84c910c61ffc994878a80ff20746bf8e23153e1afc3f68ad280b335ac02985b3103a207c2e0883900b242f419585631aaa35fc71185511a6d01666b183bd078a207c6b384390fc610ac67f86bf1a1d014e23d805300b244cc10e405980a611ec02c9303043901d601385c50b6613dc05b84f480b301d402c80270096048c73b407580b219b423d802700ea1b1c348806f016e0a4413f807f04fa1d0a03fc053043901be01385c50b6601bc35484f70e6a13f203ac053004e01d472a821c80eb16cc2e0852080df0f3c2e283bd0b661bfc27d873b05190166245807500a711ec029805900de01e6016913280b3014c037805300b21214740405980fe01b402980fb00d2016403c40fb890a399203cc4851bc90166013807f00a60c6c1e283cf00d201b415f806b052e1b9c62085131d9e1a44245813480a7122c03f806900d601b402980fb0e7639a471b807905260164347834703e6231c19e815f25ce384a03cc7331c6e39a46f483c50b7606741e585c11dba05941b6858100f103ee03f83c500d216ec035819d00da009c1e783cb0b820afc07d81350d261a441bb858902ca05a47468dd71cb601e47154169878a0f2c1bb85bb033a05a47138e3d1b920a5c2898c4082d305ec6e98ddd02d237d20bdc17b1cba39d4738857906960a74667417b80f23aa477c81698af2) (ReplayFast.packedGroup 6 0x145c017831b004e00a403c925b020e35dc6d9802b039a3ba2015c691096900a628b8823005e10ec41086790052469c18d86950e8900a6019802f0636014c013802b00aa00a47448e85016e1a446cb81cd1d1900a6029802f063600ac02a80330a2e009c35480290d223b6437f8a0a805300cc0138045006600bc18d8679004e1aa40298823104206f49298ee91dba02dc34980631df200a434680350dfe44ca02ac3cf078a358c6af8d730d220b046bd850505321abc66b402b80a600ac02a8d631abe494c6bd40558d3e00bc18d869d0066009c029881f00b60154035807d0052018c05b81ef1d1101ae43b926902ad018e6cb92531b7101560198027008b39b473880b7039a3642015c69f006600bc18d80270d2e01140158e6d1cea02dc02a88b8805700bc02d831b0d2e00cc029802b00c63a546038e7923ce02b2031c05300c6419a015c69f005e19e402980270056015405b80031c2e301c07d8ea480c700bc18d8697004e1aa412a805310ee21ec1ba80ed22fe236c4b0924723560b54355837f0f3a020c7564055805e19e4029802700521f9c07d806a808b00bc18d86970e1600cc33d80271caa0c0c35482550cf2014c4098d451ac6357c6c181b700ce301c6b3832b01f635fc6aa874b0fb6027432a819712b6256414a897512a645fc3b4876b235646b42eb85470aee140436688f480671b6c0198055005e1b6c019851706361a443a1403380c6145c017831b0cf2014c0138823104206f403c925b005a011425486911a9a35ec26a85050065013e3c18810808b009c01786a905b6145c01682b700f20c6c1e283cb009e12d4022869b1aea0812022c517005e1b6c18d80450d2e1cf203ac5810f9d01160178517005a0adc027802724b63954029880d008a2ef426a8d911b8249746ce404583da011477240638db6145c017831b00ee018c03c86af096901ae6d68d911b82476c6ce4063804e00bc18d805300aa1abc592406181f64192027c02f0cf2013c01385b30b822a4a02bc0fb0abd015628b8746808b1f5c03f87e300ae3a82019cd13154e058a017c04500ea014c013802f1d62015470584c900723ad4340818700663684352895922fe01849018de080c3018428392a2806700bc01380551c16132475f804b008a3ac403a881d00c639f40198eb909aa03e2031c0ab0072009c01780551c16132402580530596018c194806b04aa099c87f8eb880d73a6475f8eb50d024b1c911895c80ab0114017807500a6009c411881d037a015475c86730e1209541408e7d00d63ad440e80ff01762cca07fc81f166902ee426884920460b5202ac105008a00bc758807500a6009c4118821103a207c0de86db00723ad434086530d4a256405d8a1718de318c37284d51866368413f874101fe066c8d38ec300aa398207fc053004e16cc40e85c10cee07742b1817d1d7d02ee01c81b280ab45fc07681b7248e46ac3d087a510c2327436e8c7a8073014c01381bd0cda01aa01ac6bf0d5e28b4327402f808a01d40298027104620840de8055006a19b401784d118c628640b1402f806a19b402a802f020a01140298027037a00e46dd8821103a1e2c3c987d70ffe20141818ed51d3a152c0e54039820a208c41085b30b82158c76881f30aa228840b1403580aa00bc01c8105008a01d402980270b66170401a86770ac602ec34080ff02ea3b4207fd2c521e6116205dcec71dc213442a88c74806b015436d802f0072011403a8053004e1d1c4b180351d8e13442568c62806b197434086a512b624b496280351b490156017804500a6009c0de80551d9619cc0358ec70d023372035c8231042207440f806b0d7e1abc3278a31146a21245164055805e04140228053004e208c41081bd1b76015433b812b0a96319c51080ba80ab00bc0828dbb008a014c01380ff0d3e12b402a40ff805e04146dd804500ea014c01380ff026a15446338a21095a077c0138823104206f405b867302c636b207fc02709a631d42a88eed01fe1ca47704081903e3b644318002805f009c2d985c1010213242ad802e82c71abc3274135804e3bb405b8dbc81f3209c63c402f804e0204264804500ea014c40e80f91da2058c6b7805b005e06646d281351d8e12c46338c6f0ec207aa09ac02709923b4402580531046208440e81bd0cda42f409a8ecb09b207c40f94135804e00cc09a41f198f2286463a864f0ec21acc63b4199804e13240228ed10cc201d40298823079e20841e2881d037a02dc76581991d0207c433688271462193c34a86911cca0b047678299188907ce40e893a83e3207476384b10d02319c5098c6f18c61a943ae86dd218d0666022807500a6009c40e896304fe19b42588c6f18c61b94619416381f202040b18045004e132476880531d3a15243fa8c67190e05a635f84ac806b00d40cc4135877a16ec1e285b3103a207c21c862302d103e601380810992012c1de83c501f213442698135217a077c05b80331b3a365c3948db90872141452041df8cda014c0138823104206f47768db312c63a240ef864f0d2a1a4473681efa4a63ba20efc549144104d626984d1004e132402981350366319c223844902be077c6ce8dbd1b5a35343f9805b03d747dc55541df804e132405b8ea51db23bb48d28d76836701142564135804e13240228053103a03ec19486731dda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cec21d847f210641dc0af9005006e02dc45a87350052427205dc43b158e2b042cb802d157102de033843b01da4854397909e815b10ec23f848b21350276215809d08f6004421d847f0916422c106815920fa40dc0af868f0ade4834806409d88761cec110847f20e61a3c0ac902d0ade057c906900080fb11fc019847b003200440498083087608cc11a807d0856121484440838876122c24290ae80fb10ec242910280f31794035c6090c45018e131812680c300cc23d80190022024a019c48d00c2018c21d821d08f6190431c843d087e00cc035807d0e6a1b1c03c859d0b2a166c3fd8abf156e49541d385e914fe441c42883bb159e020630785c880f310f421f8ac70b22165c5608ab90bd2441c8c683bb15061724429860f15ad01ae0198039087601840318639002210fc03c807d0e6a1cec360806b08b6079440287ff1e3649542bf85ad220e46341fc847f1e663c84131896e80fb10ec03dc47f09163cc2035c063006600e403c8061087610fc39a86c108b620b491f85ad0afe01ac4019255189a165c51040398ef601ea019c063006600e4563807d159e011403fcabf08da2aba03ec063006600e45638acb0876018423f848b1e621cd43978f331e6a209c41c8f370ffe3ce201cc06300662b2c42b8a7f0876018c3fd9255074e28a2019c033007216745164039806600e403e884b146901f602285911449015e2368a72807328c4019c06100c611ec29580570c72192c21d843f0b2e167455c80330071015e3608591075a165c407881113b21b0432086390032004442c884b00fa0ba4120823f00ae2b0c55d8edf0f0644647bb81e680af18e400880571fce0fa40f3407d95161ecc53d407b887610fc74d407985f22afc2c68ab6808b183c022406388760874030847f091a35a421e843f00c501de1748eb680df0b7c39f406b887e351a031c6210c3e1722030c48d087611fc2428f2e80b70e2c6c3405787d60b8c7f34055837206ec433405385b622ea027c3e9250d011621f851e8073179c71d403588761b1404884b280671e3409191128063182c291402f82de18b4374402d8a6a36fc779402b8aba3ebc2af40298cbe1432013c7f301e100164108823004e014c017843b0d5219e418d8029005600cc0228e9d000a150498182b7005a3a0401c8ec700aa3994288925d122a3b5434b8ece800b00ac01480451d3a00bc18d8053000a3b1c3498695006100160158029008a3a74017831b00a6001476786990d2e00c628880ef1da90016014802b008a3a740138033005e39541818053000a3a04355895f11da2102002c0290056009c01a84c91c1e00cc0178e550606014c92d81071b4a3b2c018888912b62584448837502220014079807b1c6605646b74035805600a40228e9d005e0c6c33d80531da24b1c014802b00a600bc18d80271caa0c0c0198ed10caa00d476783bd008a0f2c19c869f0cf6256c4ba876b0e963b5434d8e6525da11a47198e8102aa12d403c4045806600a40158027005e3954181831b0cf21aa402985b30b820cac07d8ed10abe383c15b854d005a011476386551f8e00d634c86970a2200d476a4045804e00bc72a832b0cf203ec2d985c10abe4c0c357831a806700a4015802f0636009c72a80451d3a0cac76887f10fba00ca022c7e90ffa00ce76a86931d8d00ae013802f1caa19e4015832b00660114899931100de013a022c02f005600cc0138e5506561294027403380660114013802f1caa00ac60b881d103e1e0c6498c9b10963262019c0450056009c0178e5500a6207440f93030f0600ca022c02f0a4e0112027c7fb0fee3a82022c529226500ce6928d291096349a015c027005e19e42d985c1005603ec2af8032805700bc0158033982e4c0a015c027005e39541de83cb218900a6017805b00520114015869f004e395440f80570066013c3e7403380b600cc017831b0f72009c63f8027103e320c40e8849190100ce017831b00b61a5c015869f0066145c0138061020e1d12030c5051dd1015e017831b00b61a6c34b8029005600cc029802700ae018408387fd1d4901863fe8e791cba494c7544057805e0c6c02d87b70a2e0114013805680b700a4022802b0d3e00bc0138e550b761704406805b03da15fc647405780a616ec2d98c6d08aa31dc3118c7f0a36324a014c045005200bc33c80270b6617048ab805680b700a42b7856d02b23902022c02b0d3e145c013802f0d5219e421d882310424c0c15b802d008a01568d38c04808b145c01782b7005a4c0c015869f004e1aa4602802f0cf200a418d8697056e00ac34f80330cf6009c35480531042207402291571b95011602286ff1dd9011632a87f10d421bfc4ac8e6d000645fc0338e4c806b1d2c72691bd0ed500ae0148033005e009c33c86a90b66170401584a91db200d48ab80fb0abe1bfc15b4035805200bc01584a9004e00cc76c81071d0a145c18d8e550cf21aa421d8053104620842dd85c11d4200d473491a70d363b74772857f0a0a1fa42b68d311f8e203415b402b8066145c017831b004e3954354805322664c0c03c802b0246150418183bd0b760f2c2e0833900aa1a4c2bf86ff01023a940228e1680ab3a847428e13006a39a434d8ee5008b1fa40e54035a4ba494c77286971db900ae0179303226600a401386790b82455c03040298066) (ReplayFast.packedGroup 6 0x8e4504401380260024062444781de44cc5594441902a175c447443f86d6227221ec56f1fd910ee12786f0878b45a41668a36875f1ec439285cc871f19a488643898f861ef410843858886136a1bbc60f107d0dd61fa883086d722a48b443638c1617944218349223d0d469059168811b1a4c3aa8210810f02340438024869b20c42d685b51086439c151434b8c7a0e3417b863f0c6609fa1a4c697220e1b3c10943418f6a151219ed1770aa61e4a198c6bf100d0cbe5218e9f076e0ed48a990f70e3a08aa195cda30a060f22194c60923050c8e0248a1d08d619d441a431b8da2028c2624011802228e217cc01115490b8e0088e50829700440a542dd802242e216ac011217d0536008814c85770044546428580220a12158c01114190aae008903e8547004415842918022153a0e4c01103910a06008901484ff0044499427b80222422132c01112250486008812084a70044996422b80224c8a114c0110ded089e0088774844700448dc421d8022459210ac0111065084e008915a84230044327402580220092105c60f0f6620fa056c041015908162898c648403010c23240758b76207c2e0807483e720842d9881d0b821e343c786750ab907962f78098836732ac5fe80b519d9017e34a82211ac100fe152805f007d05a684088fe82bb0aec39340f98d261f2a04fc6330f950186008828d0512027c8944045878e0ee419a4011808a273c0308045139e07cc008815d1516018407c415d802220dc0228205139d050e305883e81ff108488f40b78836050a01acfd520ea0a9484b401f85d20e3a00cc2e907524252008c9a103520ba40d780ff0836004400c80350422273a00cc1af016e273a008c0190c82007c07f8415223206bc1d380110366378c29540ff81fe05741f78eb682bb03fc01a81e481ff0e9c0d789cf08720fbc05bc0610401007e1d3841705ba02dc00c801f1c6a0ee40d1874880b3106c87b402d82ba1612008c059005a06bc4e780610022174c1054011835e273c02c851d002201640d789cf005a0184551884f153a1b0450b401180b20064008816905d2024c07f8a1683cb06bc4e780610421022613582612125016600c801108760164258816905d2022202cc1af00b2273c03086c3043a28d20b4c0b70e8902ee1e781e4816f03e410a80bb016e018442981690425085605d82151096276210ac21501760fbc89583ab074e08764278a2c817701844ee40b7816e018405d82130c2e14ac01a8a1110a628d210ac0610c8e1904393421384262a2c4278a828427214c42d8ad6840b26cc0f9c85313b902ee03086470c821c9c05d872b231a17a41f7923f22560eac1ce9126817701840f98205017507fe1d5912a83e702dc30b852a817728d44258a30816f018405b85250e5607fc0f980ba83ff42dc0d941f380c2174c10840b780c202dc0ff81f300b2018405b8211805a082e54f884b154508160ff803503e502ee05d8adb10b22a2a05dc853017508060f981ff909e215456d41f395ae212c56941eda3c6210a0f2c0050511077e1f182670309050e1f7843881070b64041411187d2077a07fc43b260e12042478f2e813b0e64088406180c2050c04e90b70dfa0fec65e85f10022007c063818b023603fa04ec09d03c905be211816e828707942148617036202940f6814302821f420f8c425058d05a621d802d02d229ba0f7c3b91b9907b600c801f0c2610942848ed283d736041b641e5936607944ec83ef1d6626820f2c06110aa27520efc39f087107768b484bb01b2146c48c41cd8df642da0e5c3f90dfa20ba0dbc3f9125d03fe3429127023a03fa0d9c33310f902de2f680b68337031c8304199859a065e122818781b20aaa0bec5e902eb1bf48c6416f8e420b120b1c41b058d055e1fd818a826b17b469d412b87ea0ce2088c2f70842377a083c2ef06fa1e741ab40ff887610fc2f4855c81f705946ec40f9808a273a030c061006a2682078c6e5118103be3c18944813b216c42c8ad2808b06ac02281af1365011603080450d861afc51680610a52027402b80450d86215c518409d80c214a402286c30d7e03bc2f28fb3016e027431185f30c1203c44f9885113dd03c60b58a35102e21445588ac114922ab455c852f0c4e229c26740ef81de2b5c42b8ada81df21344288ad2813b018421d8529013a12ba05bc43d08764982056c22d03c902760af809c80ff0b648804045808a018203ec6090afd018601689b880af179495b4045887614a425640398f262042019c6090b0100b601681af007100b601680330b222722019c07f005b00b42b3803302b2057c05b402d8072122c23f806100fa00cc23d86410c720064008864b08761f5c01683ab1cd6024c36080ad1022056481b852b0ba61e4c18183e907124a1c474911901da159483e402d806610ec0ac815f005900e603e8033087e00e4022805714f605642c0405780fa015a022c60900ae29ea01cc07d14fe16442cb859d14f629dc541804500722a2c05dc84b150d020e20b918880c3018423f808280c311fc019843b090a0184110907b0d1e10ec242803300c208d4881822120f605640af90351b9e402a05bc0bb0b3a166c077407d806611ec00c8011012600cc0b2807c813b10ec21f92d080fb01f4019843b013a02b41168221016e4162077c43b156e00b455f40b7815a)) (q (ReplayFast.packedGroup 6 0x3c00b8021038606f400e833502be0d848d4807b14291896395873905851866838818e8bd70f642ee81828b7712bc56445558aaa296a2d1c4230c4915e60e181bd07e20cd22aac4af0b76297a257c579095e063c1d281bd038615543d982c7076a0cd40a985848b130a3c39c8286895f12bc2bcc9d710ae274a257c555006216241e183b50c16063c40f86490c76003c0e181bd003a13142d183a515660cd4235815f095e15e22d1c18f004219340de8621156635e22c4c555094a008400b860b0852063c40f86490c9a06f400e911f0062390c2628ab30a7e16242d186210e6646122d1c63b031e190c32681c30c4616d4008886d05d61d1c35f85788b131554305911f031e18ec0078031037a2acc23581bf1862023c3608733095a15e64e389c30b1a26da2aac9d7109a276a12dc16b11fa23fc345889f04b62212281c50315b2215c56a450390a221345684501875a140220cc1231af9031e166842c818b05cc2d1408f818a0e842818419018a031c047454790a6276a0f5c4210b39031e4d5863b001e193400e8395075a056c0b0819f135a1e343c889d303e6266c1fd85f1020e062c4e381eb018d023e4d5808f1362106406283790c76003c326801d018626641ca83ad135a1e344e985890802151c08384f7138e26ec3048578883310642aa81a5139915562f5885b0aa917ae2f589d2883315542f580c506f20e541d081610832274a309c5ed1c61106630c862b0d0a106442d8a5e88331064309885b140d184e17781070c26216c4f64613853e184c2f4855f0a6a216c55e462b835626ac4d6899b13320bbc083829f138e48e44e14629859a1872312c7210581186642b89d68c27216c55a45eb875a03122e2c84b150916ee42c8a608b6721644298ad88b47207c21290e689e3298c52d8a81034a27f4083924d14f1123e2478ac510ae2b220f5c6430c9a17ac29a84f10b0a183c3e640c5837e070c0de91930a02155406281eb0842274c2cec85113b503164e980c50b13216c4e640c593a626b41bf8401134605640de81ab0a8e3b344cc80c50266271c30485790aee26ea2bcc9a30c3a21448d1922513b515de30485228aab023c4d8443390a22a820abc5f102ad106642d8a68818b40ac80c82611ed1023e062839d011e267a065cad107da2b12047d193018a06f404783b50386364a062c419011e106c51980cb0866106406244338832023c20d8a33031e106421980ca8833155406584191092274a2aac08f0836276a20cc3a90a01032e04784191336023c20d89db019606bc4e9884f1399032e2aa808f082a06a44d589ad011e0ffc4eb89a312ae032c4e14555811e105c4d34383914a0e0a065c2ef02da0f7440b82450d16227472b8998811f06bc065808f103e15541f68ac50ab321245664555811e032c0d7881d103e153e56c8ad1109e2b221f6c85510962b52065c08f07da0ea4065818f103a207c5178a330867212c51343ed811e0ef421c40cb811e0ef430c40c5909228aa047c00f0382005c0e1801d018a0fbc26483d10046023c36d915d0195031606281c1002e070c219854e818b15641f680c5149615dc2aa8a468aef1b042bb40c5837e06f4062455590aa06bc52243ed87da15522bbc6bf001e005c049454f87a205c4766808e87db0fb41f4854f1d9a15dc280899e8aef18ec32681bd0f1a158c2bc858904c615dc7ba45898db606f42bb8e088af306f41358267209a15de41387ef15a1158e2b1826b04ce41522b1cf7d04c63e422acc5550866464c4cf45558382070c28183d08a9f008c2a790e68aa3417c84282611f31153e4cf84330a02275c0d789cd10aa274a281c00f002e00740b880c3011d13fe38383f9238d138e1f5800f038206f400e82e701bf037c8e3418f89fe06bc27189d70a06063a2a3c1a51335063e0c789b08a431e941ab418f902a26ac0d581a51332266c42689db0c160d0491289ad134e0bbc1bd818f1cbe04a409989c309a2271a28ec1ab13e114462948a3e8a1b0a9459b450b85de397a282c5e10c45138e0d584e289b705b430284da89d714a431144e99d3e1dec274856089c706944cd8507034a138c27584ff0a0a2662283c00f003a030c1998e428a0b14147d989a28a0b101427b89bb0c3a140e4cf82cb0a031b0477344ff875a267a27bc5e50a46149c37d8ffa89d706bc4d844e386f226ac0df81bd09c613dc1da8a43140606bc4fe837b13f627d42758a050b1a27fc0488d7089ef06bc1bc89fd06f627ec4fa81c3037e0db40ac84f689eb3a7c39a8ea289c7138c4d581af06f206fc0e181bd13620dec4d6899f06da056427a44f7837e06f427ac6c10479138e4d584f50bca138c31180570be60ed452189ab197a26fc4cc89bb02da177425d89c313b6271c72b88170a5e4b5a271c3b51486193401084f50a7e179488383c3103a192400e861f0b92138c26244f5837e0de427581af135a0dec4d844eb8292451a26dc4bb11e1134e3bd90cc89a3183c7fc44c982e220741fd90e689630c3c8b84437861e10dc8ba44a58c16489224dc48f150a2154540448f90b2216c56844838f621eac1158e9e88ef0dec86f44738dd611cc88f85ad0b72441c1dc86d888e70ed41e0910708d316c436c445985621552228c7c306ed113e1bd90d488972f845f2879b1715112616281c9057d01ee246807a818b) (q (ReplayFast.packedGroup 6 0x13ae14088090d6e39bc04744e38f6a37cc2db82ff23c2477c38e871903823a9c04742ff85fe489a223cd9908b61df41d281c10f6e202a1a6c81d1a76116c1fa877d0b5e16b437a86eb069a08a41df8759107e1c740e040ef874a03bc55987830cf2202c6ec88110452111c36087190d3e1aa2264c7b70f5a023a0a5c24d02950a7e177837d053d12fe38c8472895f022c712808500490af6125824905790b8e22a82e2893707ac3db8d9e891f42dc34286eb02e6120e38e845088b31c7410543238756242a096c3fb0be20c8c0ab804d025a11ac33886d282570e340954435897e023a090c121004a11842ae44258df61c04965874308331db410943ed8092254215ac5e10c4616dc3bd8e9f24920ad42af43c387860eec147438988420a3a1b0c96506c2216442d88531a850d864b283611a1a213c6884363977e146c5e5436190962154687434b973e21545d04349973a2f8c197c85717c104ae17b812a85f3091c16d8213195e3922171c6bf0a4a12da044cfa701110b7637e874281c315b4819400f801e038216bc00f0dcd0b56007832e8563003c32d42ab801e120a151c00f08b1021e0078086852b003c1c44291801e0d22147c00f06c50a16007834a80c3003c0304281801e0b8a0a5c00f029509fe00782dc84f7003c16a414d801e0532132c00f0509094e00782b08457003c1554229801e0a8a113c00f052108760078280842b003c13f4213801e09ea108c00f04c90486007812083d7003c12941c1801e08aa0dfc00f045106f600782268337003c4a34173801e087206fc00f0429032e0078212811f003c1084025801e009200ec3b710561d6200bc715032d003e00b899f011e141c4cf82d7003a003c247401d802e267c04781a909c5003e00b899f011e141c00b899f011e0b5c00783a10af20fc420c400f835e06ac2578a851332267c16b800f002e18ec0df864d037a1e342aa81eb20aa007411b908702be43d200ec1af001e267c00b815b02c20e542789003021629d2007c00f05ae267a007c00f035e005c4cf808f07d6471c36d80230c960a3c065854e801f005c4cf808f0a0e005c4cf808f0c92190c31d81bf0c9a06f4247819b09fe05cc5428a4d102a06ac4f3816b07ce003c1f885550f1a07ac53881a5203627f417c840f22d23f347e488ab052a227c43383091b45003e00b899f011e003c0e081bd003a037a17cc9bf133603644d342d7802e14020f5ca810ec6296a0e1c3f50f21066e0cd8503150903161ea8638804302d46168626802f0b5c00b81eb018a0b8401081c3109a12bc0bc851c85af031417089b0802f005c06241eb818a07ac00bc1c1037e1c8421182c9002e007428480e683d7031401082e1150a0b5c0f581c2818b0314172802105f228bc42c8173144d0be606282e505ce283a0f5c1ab0b75070e16b8e0c8197032c1f685588337140c54088491511063e2f084ea82e706ac25740c58042275c4d189a7102a0f9406289b110b2215c42689cd13a6276c0c78341133626fc4d6816d01b2303c8b440c5934e268c122802113ae0b2c218843502e6276c32580c50b7a266c88f870b030e26fa0b9c84b02e5063e0d084ae80430084218818f033610940d28a528337063c4e98021086226c40cd81eb1359066e01084311362063c4e9859d004210c40c785b313360ffc4d881ab13320f6416589d306fe10b447e88a90846269c8b489be831f267c0108431031e17c41da81bf001e06f400e83ad220e1cdc37e86fb033608f20c7c619139a26c40d884250a8d05ce0d789cc804313244cf82cb05be0ba417283611362268c320817306f20b2c4cf82df05d213241b082e5134626c43208173103a003c0e08017003a063c1fa82f9004226720c7c9b1037e070c4d5837b070226b44e98475031e06c20b9c9b1134e100c2648999103a187421689bb11fa23fc37d88a9113e26fc8b4899b02e6439c1fa89ab09ee395c4e689c31d3e126a2d9c9b1139a126e42d89d2891f126c2478a7c85af16cc2e28a8883ab075416b470790a62faa367c80f0e6220fa071c7450d9e1d1a070c0e301c200940a588d28def1b0416f86f1847e010411c436586ce0d941e846e98f5e0bfc1b846e78bd21dec74f86f50dd620c440383b70d5a46fc10846df8d6e39622d5c5db097616aa36bc2db21c91b4e1fd91d48d9b19a4333882c8d971e0c6ec84468907477c1cc87b50e321c74171880a865f120c3bd832e811302247c4414d871a053206dc00501b51a9e00292ce80d71784035408d83860232269c5e909a51a961f58db489cf19a48eb42bb87820aea18dc4e7063502b633680ac81770ef405d469f8de62802346c0051c8d095e1f18256860b0f8c18242178812085a10dc90304350d6e20e835a84ff107413f414d883a05322bac16d0ae91a261ea89008d07199c83542a188120a8233dc3a51bf919861cc8ede85770f3c15d465b8c1e0e24421465385fe1d62327c24713bd141e1fc85068c9707040e1881f08360f42323c42307a119061eb83d913c118e6202905d129918b63cb84768c571d6c22745a386f60bbc18e45078dfa471a27fc1bf0382168a219c37b0c390d86007801d0186390c17284fe851f0fe40e081bd0dfa0a3c85b85068043179488387390e6e32f430c800f002e008400e8789235e18ac0b2805706c201ec2198a9a8c57) (ReplayFast.packedGroup 6 0x193e37e86d68c9b1314322863d0f99192e12382db050d192629a85e70911190e3b387611841190609f80248c7718ec5f4885517d518ee425884f17cd18e631c88590e0d18e65d1884b174118c61bd8b208c5f105487842a786360a9a315c797065910be217839b0ea51866129832c80b308a438e80588baf0fe452142f987f21bf40e587030eda0be22e8c2df03f20eb411c44738e4211cc91285ad065a1ec43d585bd03823a9a2e6c6a70585171638182288b7b08a42e645bb817e00922d9c62f0e42108c360897b21ee1eac10e45a98d361f520fbc1f7010a40720e9c6c1075a074a2cec3ad0d82203c61a8811245e3b8c6ad457987be06122acc2650a2b1adc1d28aa889d3004c8dd44af8a4e3282212c44309b90f1635d82df095e4cca1c4c2d9073a37ea1c2c86b0c610c36172904885431b04404426d85be1d1a0d3c2e7034d085e1f58558838b175c3b3906c835b0b6c32741a187ca06820d3c6ff22cd06861228216830f17c40ba40f581ea06841508bdb094a2d7c0c382cb038a2e6c42b8403035a2f745a383d7034e0c3457941a7838a2e6c0d68b4707ae0a845ed885717ba068407a84a516be100c0c382cb034e0fd44228b750e5a1c7438c838109fe10b47758bce830f061c5a3826d035b0a845ed80f510ae3ecc5ee418785422f6c0d080f5030e2bcc0d68b9b10ae100c1eb82cd17ba0c3642383fb16220e245c4837f0619061e1508bdb034203d41f181871736215c20182cd17ba069c1fa884516ea1c7438c83810c3a10b45dc88ff0df6227c27f8578834f03d41508bdb10ae2f742f28cbd220e2ee436d8020830f0a845ed80f50342458c06f870b17ba2f141c28b750ec6069c2ef824522d2061c455889f130a077c83643858342106c1f4843907362cb219bc7b102850c7e45588ad10ce239c85a42a1854206ac07a42a1866e2d7c150831f16e90cde07a84a503410c362d9842c8543068407a81c517360694588834117120dec177830d15e60f640b584010c163ecc0188bdd1772205472f8bcf0bc24adc5e2851722d2036430284bb115622bc45682d310ce21c447387970542145218fc30d01ea06841a0860b244a0e9461a8b2c861b2d1c57980f503420c345ba831f094a2d7a18fc1c5173603d40d0834117120dec17783d902d6100416682450c3a10b45dc88fd11fe1a2c44f88150b52395c9048bdd179e04142748056861b2bcc0e28b9b01ea0684305907117ba48945af80311772080e372802083432f7c1868bdd01ea3ecc5ef830d17ba205c07a8b47038a2e6c428840717b641c45ba81a115e6080c5af83c5066e0c7c5dc8b8906f60bbc30e8257165a2f3c360877b21b50c7e07a831f16590cde2938424863f1b0483881f5072e08e41d886f725961bd40f3420397360b34101831f1621080e0d280f483432f7c1868bdd01ea2d1c0e28b9b10a22f6c8388b75080e205c0d08685216e4bcc0f581cd16221d6c33786db0dd62f3c3568bb902da0cdc5af871f04062e241bd82ef0b3a0f141c284bb17890e162ea80f50e8a144428b8385175516761eb8921124a24a434588e110ea22dc21642038e3e21445ed86ad0422080c34e43c585be2cb219bc2cd063f005c5e241a7834e2c42186c84d04db2e6c0e2c1af01eb2f641868bdd01ea2f7c0e28af304da0c7c5cd885b17b60b541a684e303962f3c5ba862b17110c7e1868bdd04da03d45ef841b02ea0b9c0e585ad016e210c88f86970722478a139c2e71fad09b60e28af301ea2f7c1868bdd17b22d1c1f1826d1736216c5ed82d5069a138c5e78b751712395c200837b113e23fc21682cd19822d7a136cbd9038a2bcc1868bdd04da2f6c2e98bb9178a230436d918d0bd24532136c30d17ba0fbc07a8bdf083601dc59641c5861a2f740e28c2b168d07161868bdd216e1a1433780f517be211c5888bd903522e6c202885b07ae2f6c69184e30dd62dd45c4822906f60cb45e283c516bd03d65ec88531736068c2dd8af3061a2f745ec88531736213c5ed8957179e0fbc07a8b471a320b9c37e81cb16ea43647eb875b07be16740858b8907822284177828911c20c7a07acb11082616ec579816b17b2214c5cd830d17ba174c5dc83ef109e2f6c40b83e3016a189c44e88a3115223447148a5d075603d48958b5e81eb0eac02e89c5048a034434582ed01ea07145ba82ef171204e486c8897059621940e3826c838b0fbc22d877d0db60cdc0e282728b772f6442981a9173515562fc851b0a8f12ec8b480d90e2a2462186cbd91096216442a8bdf17362f6c1868555168d0c365ec88591736068c5ec884b17be21645cd885517b606a457985471772174458885bb16be103c18645bb88361c84170832d23be3f5c3d887ab077206fc52a86c122b10c3658883e702d62f1420d8815052645a406c824501d622ac4338b2d113e261417480770752368c1f48b75060f0c1c1868fcf03be20a22d9c8fd115245a45e2459d8dfa05d485b85e915e615e672b8bce8abb0fbc7eb455985ce3b5a2aac2e707d6153e1d58dcc8a8f1b944608bc48a3b183c1da83bb223e4cac15845078c1e14d42f4881d105a441c3c283b507760ac436a911e8a0719d423145019016203c3a1876d0d5a070227fc5e902e620b2278c3990f6a477c210832d0e3a1c6427f84f1011d13fe35b880e89e31ba47e0929300e5)))) (q (q (ReplayFast.packedGroup 6 0x2d3a2d5c2230b99146e40a85aa834f0ba40d3424b8a36092a02cc63d00b112861f8901283ef0b7c0fb41d385ca074a21bc7fd086d0436250810c8ebf10143af464f87f2193a17ccd1905f11aa600a80f485ff1ebc17f438f8ffe0e3a142c41d0509096e1f1825a867b19d419e421b87ae086a203c403080e2d9a274c0151681130e25f83f5071206f42d7882f0dea070414a8bec8873214c3ba438987ea06f4418438385de370a16cc3f50f0e20ba11fc3e302d60bbc1c14207859a2d920a7cb950a362e5a05ecd990f02023a025c4c323e9011e0f3804b008e055a041cbf70fa2329200ac14f07d602f416c84170872068c1c48ec1035218bc1d5820701060052103c41705b2091c1038df70012004c3dc402380461fcc46a40bd829e02f4274817d0c76106c0ead1170e9507263f380d910aa2f2a0d3c0910d8608fa05ec14f09d205f40b1874d029e0fac0d482e71fae0f0410b83ab02c61b0435481d5245e02f404881a703923a3a05ec14f09d205f40d1816307d6185c1738fd707561b04407827b0f3e07541e0828d03a603ac1df852b262202f403d88139766212c5d8480d96ca2c5c404c0d9179520065b38b1901b22f323a6c74d1669087e3a387430d5a39dc10f87268f972e3442a8b8e8ed72d8c42a8b648b3b2c7438a8b2889d3053c17383eb0ed6068c274839d08720f042ce83330dfa34643868b35109e1e6e5b18b150f362ef22cec76b0c76053c274839d07d60b9c3178c350b3a1d364258b328b3b053c274839d07d60b9c3178c350ed62cd2274c76b029e0fac173862f0c2e16740c381750dfa072c27487f90a1e3a4c3a6880107823f0c3e5884f17a6165c5d748018872056c382474d97d22f5c5be8afb053e2e42274c1cb0dfa0ccc0c383eb05ce18bc1d587031fae1db41e08fc30f3e1aa4274852a8b3b1dac31d814f07d60b9c31781a30ed606a42ce8b3510961d323e5c7270f9516ee2dd8b668ed7053c17383eb02c637343e383a703520e743b547e796c603645e4476b96562c845988adf053e2c7a3a5c9c116611b4e5b1916917911a6658a8855162d17de5e48bc3170a2bbc14f8b708b772f348b48b1889d307243f3435f9606395c56e40838d4a056c1f582d90c5e0e2420b82470b0a01d489f84e8802b1a9420b82d9048e0fac8b080830d320d7c36983890c5e37dc2c2801509d3438c6c583d0840f448c27483890f71040e1038f470d2a1cfa05ec15902be021408180bc86431d2c2c2424b8bee3bba0e4c69903921dac88c40bb81760fac1908438843f092c10f405182a6056402885ba8ff3441c41785e9263d0c5e1888316847f0e9c11f407f85b2091c1f5807e8fe71b6c09d4081903e02023f7c5ad243d1fae31b90ec8e9714ec3e6424983a2011486e40a9849202a2329c53b0f82194a030c22300c101fe03f874b05111f9e0488e8e8fcb39fc14647e38fb62042369c8210da602ea3edc4ad0fb612d23efc4c90502202a367c80f0d9e20423edc04324011ee616c824707d63c6403f47a1a3921612016c80f005a12ca3acc8030e8d00e691780388d9f19dc26446738992203a308c28d0ce60a1a2e6c025017202a20a7c617029e294c3e382d30dfa072c61585070eb61e842e68b9f15d22dfc5cc829f16d5173642d8bd3171a2bdc2278b7885a70d2c104c85b10b22f9a0a7c14f1b32346431c82d30f661734104414f829e0ccc31c860f244a07c43d982c707821d64367874d10b22dac5aa8b97160e2e643088ae88e9b2dec5b28bcb17aa2c5c57c8611887e395a0a7c2d31856175c38181cb05f21db43dc814f0c222e545aa8b97160e15545d1461190a62d9c5eb8bcd163210fc3a6414f85a61c0c0e5876d0f7206dc2d78c2b05f2175c0a78b6b16aa2e5c5cc8ae9174610442fb87151cae22744c6883b0f2e18420a7c2d30e06072c3b687b90eb6175c615885316fa2bec5eb844f029e2e42169c6390c1e48940f887b30fb621645ca8b55172e2c1c28d82d28fb72efc1b18b6517960b4c58b47d9897e0a54047871d06ed1f461f083df18011f2e1728a568d531b041d6873f04f6203a186c6c1075a0c320eac6f90c6a18cc17281d50d511ee622c84bf011d1e161d18c348d9f03044ef81610d9d173635b8781100d0b4e25d80d905a5082622c8785011d076e307922480a70b6c12383f100a60a24104873f0026076c2e6469f8dfe1a7c39f86ad011d1ea63a287430d5a08723d0c1cb097e120c0de479f85ca37523cdc55517911e161258d4a889b0fc422647759782146c5e6476b80260a323b4c29506ed1d7e203840118491d763078df2829f053c8f847598a6a183c28f4755a6060a2a3a9ccfb17fe395c671474d97822bec5be810b0bd51d2e02391c28de746843798bd28e931d442bf450b86f6142a320cceb1812042c69040bd8c8202f401247418bf617dc586472596aa45a45cb471784960a32323c81f048e191a08cc3f7004a02e408c818a8c6318c458f465b8e2e196c8f647178c7e19148f64711847a0adc259470d83a20b9486447098bee2f32383cbe90b322f5a382c5af11d51bce5f3876716f11b9e36c808e8dab2c3c2cc8b148da71c14379808e8c83190401241ad835a03aa354c7270e7d1a9e73b8e5509651a7605493090986132233cc53b0b05196e1808c7c8c83088c95a45bb828e190205cc0b90b75) (q (ReplayFast.packedGroup 6 0xe742e9863b0c9222d44258bd51796165c6f58787176122d60d480150ba618ec32488b5181a103c2fd8801032622ac44f898517d60f9c6d18b4f17ae2f342cb854d176620a435f85250db635240cb48b58ba620ca435c1630712219e1a5874a8eaf1c4c0de8756906b1ab439887370f631af404747578eae2c2c0b1813510f91d5e58585d30d310d2e1f4834a8e2703d43ab820b0e251d5e528838905a50cae5a285991695077e35b8806832f45a4455889f03be065a0a5cb510656052c3ab87b110962d9a3d8cb650efa48ac1c3859716ad1d5e0a5832b02c603bc5ae871d8b1603d21c3cb6512ae2d720a5c14b10b22d52105c3a508b20e1c10587190179052e0de8617029606c235cc7b116a9052e19587d702950cae5b188550d71060e02e832b03051ae65b286b90de32d8c4278b668d731e241c48b6301ea0e6e2c78b5c86970e6c1748dcc837b0d2c0de81a316d50c063ab83008ab308e437891248697068c0de871d0696156468087890e3a1564169434b83e2068c1c4834a88af1ae422b471d8e3a068c52847d58f3a2e4238ec1a3037a1c4c07a83a5172e18e43be8dd908da2e4a389c4470c711c262c5859318151bde2c5859119f513b63cc87a5171906f627681bd0413216c5bc41bd89da10a430b820907ea294c42d8cbd019a211c57b8bbd0dee12fc38e8b4b179206f469c88c08bf317e43844209841213b627687131a3217143e2c85316f91c4e276871316a20d343d8c85316cd1c4e276871310a62df40f882d50f5f03d43c1c58b16e51c4e0cf8713069a474a389c429069a04d422d86db10a621b40108bc08e1f1ebc737467b874a1e0c33d92131016204417d86ad0fa913b6276885916f513b61d284290c7230e413242f3820a0302178c72109d90bb6177840921024992068c607102e103c12283dd0c4e2274454898d0d1638a452e82ed05e60bc409483710f2e20ec389870f053a0342371c50906c11b860df8434832b103c0ca45ed883a1c848c782bb058104862f3812089f31b6c650443589f244f422f84348a730034004815087a30ff41e844258e5a03321f2c48b1e750e16026846685fb1a5c04741c7884a0d0c46941158bda1bec416876d197a0ed438084bf0452371c04740d585fa045429c40d1848a0f741f2816914ba1b8c0e380d501a20e1236ec24507c60f92331c4bf014a033434b84fe8c9f1bac37a81c1099222220ddc4bf08e206ea2fec4131152263452e8e29019e04a49698d3d0bf9151e303854686b304cc1ac894c85530aa44c8446189f213ec23084c1004917f620e8834808f0fec2f890cf008d11261df83c705f611222dac4bf065a48942d680ca898712fc29887d905620a543b9919a837712fc27f81730dea06ec0e0448391a245a21c4c48309850b6625f838923c21f1416c45a38156234a299c37b1f7d0d3e29990f9069d14ce08587650b4514c629a88b484a744d431341bb84a6411a0dcc1b903761a2a290c5fd248110962ea84bb0a321092147c3f5051d11be390832d0f622952217c5e10abd1036206894c86b71adc37c8746866f22cc28d42f58c0a14641a842718dde0a52137c2ef0a41073e0e0910681771c7419b40b3902a05b406386e5059a09141ed8403115622c4467898510ce086c138826f0fa60bd406a80d10166198c43588bd039d02c63d2847680ff091c20b82e707d620740c381750dfa193c0e5912b0b6a01fc05d8f851c920d6c21740af9156227c4c2888f0af241b42988533016202bc37086dd08dd05a605a8dd10c4d031e201837b05de05a406343058bba02d4182861c887f10fc31348d38bba473a192c3251c9110f621e854b205a15c4848427984f20112195c0f30655191e0b883f70c8d23163d98142871312fc1c484718c6611c216cc7bf04a6070416c44718e3a0a8a237c46f08e20e120f7c2e10e4207ba0f1cd1903c5171625f81b703961c0c2e285ad1189234686580c787ae100c06348c98e160772463cb7b10aa2de232dc3eb1ad90b765e4810717090a861f792250b5a18620f7c16f130207ba0f1c3f50efa116c1c682f70dea1bac0f182110541087e10b82e703961db417c8d19036e16d42d683f90dfa207416e879f0e8e34fc7e1821f0d220f04006865a881b22c44c9840c8c3312fc30c86f5220d23163b6883f0e3a023a2d9c7210b66477c65448c395e2189c5a248b9a16e17c4757866f00b207aa37bc1cb097e02940668697037909de0e58175097e06f42d6871d22bd052e5b28d2316c5003e1cb82df03ea1bdc007827702963a1a45bcb3d0c4e2ba2095c77d02550b5e74f82d70dea1bac1084439901e0dc41b786c10d5a01ca0a7c439029d22d62f4932f0a0d228675d88c0912b0b7c65748938e161c6c41d828121a52236778883a911314ec91348879632214c583487d9632212c58b487b963221e64278b1490ef0b7c38f8e0090df214c574486d967a214c5a7486996fa212c5bd48619722212c5c7484383ea08f2420cadd016a2bfa357c71f0d5d20d60fa92b304ed20ce57d881b90962be240ccbb7053e2bb23f9caf910aa2bda3e8cb4b10aa2d323dcc8a90b750f9631380b518390c2e1f286e5102a189c05a889d1146361434588d1061507762fd81dc8f0f1e5c485439f87de1df422d8d1902220e7c1df81e28d5f1abc3a247759c3a2b8a2e6cafb016a) (ReplayFast.packedGroup 6 0x33638480cd01e22d2c0e4c58f168903c6313889d115245a459440cd977a163c5db4059814a0c0c02c81c9019a07bc11591230fa207bc17087c701ea06a431787f323b20ee413481d510aa2f240788bbc819b072434c816d00b21d043b580eb019a103c0c988ab130a227c05287c701ea0e440d4865b0fe6172c3e883df24121d2c17481d5102a0c1c84041d58b262f9a0e4c4f100b3029402c87cb0d32072419681db0f2e03d486f824b06f207a417841c980b21a640b687cb05de02943a0841b0ed603ac20480cd032622ac0ea87d121021d2c40a83a717ce0df46ed40cd83921daa02cc0a508360c0c30b805905c2153c1dc82e308dd0166052841b019a09cc2e5805906060eac0f381ed16522c740b6840f22d222c456f8b1b16422ccc1ef82a283cf0eac1818b17160a2c0457f8add102a0f84204824502d612f4185889d16162bf43ab8e5724120ba436080ab161e04146f381e70cca23a2139c3eb04e50a8e12282ef102a0eca134d2250b7216b419687bf0e4211c40df8d4b22b213f433582a284970bbc205835883db0ba436081e71bce1cfc38c880f102219dc11440cd835202960f6824b108e02940668b9f172e2ba41348b990bd2238433181b7172a1b6c4608b3c84d3163c14f80f50f8e2dfa125c2690f8e092c05281ed03763402134c0a5160e2dfc1258b9f03da041c07a86170362123c2cc8b98849702940f680cd858e0b5407a858b173102960f6885b0496142405280cd108e1a5c1348b6315ee0d4c25f82ef06f60b043ad81731ca62f4a160c4030c26072c5de8629169509a630b824b03da0b1c2e281150a12138c03882650dea0b0407a82d5014a1e5c134856885831424160424b90b607b4260824b06a72e343e381bb10f1092e1bd885b09822c545e4824b01ea1aa40ed8b4b09062d8a125c4c110b62f241bd82ef162a101430b894d018a11dc09988af115a1e5c43888e7065a0d4c0758b630fce0a6418f84830496376c5a58bbd136a06c2260c1ed058e11cc2e282d509c603d4260858b16b913062b484c1059a16f62c58b448ad3162c5c344c1818a162c58743c58c5611da160c2650d6e0b2c89c8747098214aa134c56f0d1107b60f682d283eb11c40fa422b8e420cb421182db048e28f411582c104d2448c39f87a705150b0616d90ee83eb07d41ca82c10bda09341e241ed8606185c2de81ed05c70eb436085b308460cb439083af112a0b7c3d581bf0ad214ac04884b30cca1b120f6c5bd075a1b0417180f503da1e8c03884c10b9e238c37b45cf90b216f41d686c105c607b43d18071098203d45e5846d1761130613286c1075a024422b88e30e210b8e3d9880e83db130407a8591172613045aa85bd0122130407a858b160e2e5c5d08b9903da0b8c5ca44c189e203d42de83ad0d8221644078797098211dc58b44578a4a115a2dec5bd164507b60b69169116607b22dec85916650f561ea8e1889832e3c42c8b7e87c70ebc46185bc877f0f8c2e780b5030a228c49388a702d60efa22cc7b30b090efe26084ce86330c6490442c788b20b1c1df83b50e26193c88287d88beb0bbc12288a51cad00762db801c83db17d40f64569a1562a4445b824f0d8211ba0f3cde70ab21a0c0f380092231150e1d286ca863f2534099816d07aa03141bd82ef063d13461dc8a5483db15a428d417588360fbc0ba86fd039616b43fc81ec8983150c4a142b19b1a1c8c1584121903e183c29a84d1027e051c2608120805b1acc01648358d6e20d2230c5e708c1243e1ef9110921710748e84325878e0c920b4c3e302d10d463028350856b26f415a453387aa14ca09ec405027922261f7912a8c93159c32444718c7a11c203fc5d300fd1c4e3d6888880b318cc02c430186061c4a080c10106010c7e204831e92130fe47e1478d88aa48242bc810501561e3449a866f11d1241e5e088c11799240e4608bc88f1b24d470885370f19022604481808bfb0b7c2fe402d8f6e00b2480c16102ad23e640b8ba291ef04742694843872a210a47ac3b51d9104f6209840f19a9035609e80d491e303645aa48ed85de37b44a644c182ee130245bc721152222dc33385bc91d70eac47148e99972444a471c6df04c9238637d86628983179c2e484c1024123562e68bc091a315bc81d48cf8b1e2fa2461c2bb0db122f60248ca0873f116c3be88110d821cdc1cf4183930626244548873032222a440a816d032606e40c1416f874a046c0fb82df07e605bc91291bb17dd22161fa888486572d141958b3d0b16058c07a48b78e421d0a0b7c16f065a0f1c1dc824f1be208a245ac3e9110b0e7489548798c2e03d4417c5931f951ee64548e288f03495c161477191862eda1c6c8b717290a1639c882e842b084c17b838d050a08540df82bb0d79053614287810ee2053415d81bf04261af23c3c5a9101d1d5e1e4888516990c861908580866f0cdc0ca46c58d8a0902389c0f50c931c4c32481bd029600543c387b903521d5c5a6884b169d1d5e3ab87870f72103c2fd88330c4e2274454916903262f34425880890d7165c5d9481b913a189c40d47b982c6219a3c3c75703520e243c38555109e111c5e44787802a2bec5a786270f7222723abc75710fa111c43c8b190eaf058c1c486988c931d5c389814b037a21ac32487871782212c5df4787888e2f044278bbc8c93))) (q (ReplayFast.packedGroup 6 0x2e52150c2ef0b960f745d182a1034e0dec131831885bb01640ea822705ae028400c825d05f23a7c36d82a110a62e5c4608b9485af028400c825d03aa1bec30989bd0e021db4109843b011e1ab439e852504fd0a8e1cc8211126109fe02c81ef0b2e2e4c4298bb284bb075402c8a50845714fc15341d58142006403f85d303520fbc444815b072207fc115854100b20c0c0ea86db231a48fc2d785ad1d26160c38e422b803202840d483ef03fe01fc2e9805903aa1b6c8c685e90e0e213c5e941d58542213c5de8af712062d2a00cc25d04560b5c36083a903aa016418181dd0072204433b80190122165c409422b80b21d320eac0590c7206a40ea822b04bb016431c422b81420fac02c81ff0c75075602c86390456075212cc3a90d8209fa0eac0591066016405080f50546068c170841705ae07fc1d583b7077224ac16e884b06c6205c1ef816b0192028402c81d5177e2d3443e8bcb10c222a405a841311820bbc52e868b019e096412e82c51f123dcc38d872f0d9d0b7602c8bc117d62d3c37282a085af016431d42a38c760b8420b81ff07560ee4735827f0d6e1b0435687df0e36295213fc811101e48bc3bf827f04264562115c22b05460284170841700b218ec0ea81ff075622a41dc81a310fa2974714894d019e04a443082c50dd21b7c109422b80b20a8c57d80590c762f045f588d5169e1b946c2875b245608aa151c0590c76087c115c5911025087e29281e6834f0dec1ea40d1842e087c17382730782034448440f19022203c1d88d5b1aae3c747a6816681a314ac191922b21ae069a050c0a1033e016406880f10142068c35c861714a6089c0b583df045607bc72b889d0546205c2c580f50d5239ac43681ed048a12f2151c05901e2028406881a3044e1ae430b8a5317822e8c20382a301ea1aa4735886d236610cc0f642a380b208ac2c581ee8457016411383df02d6185c52985d71d3e0b5c43686db03da0914115881710a612f444e838c84572f040108ba282d31f545f440d181e2016430b81cd0ba632f437d86130666089c52986b907a63a7c3ad886d03de162c12280f501a239ac0f640d19cae22740b5844f11f212f2050c0f1103a0164181861704560344529816902e207ac97983fb216e30ac31f86330c7a1ab40f78269084e162c07a849b1202006c050910e84d30e6411fc211101d05a68a480d1835203c4134895700b247fc18180d116322c04587841106be165c44e8b09131a0c8c3cb883b0e2a2c32068c269045601648ff80f1104a03445b38b5915c60e1c40b858b0d522cdc1df8b5a81a308ac13480f112ae10a4412840f01a203d43548e6b02d208fc576855515dd08fe40b840f02da0f7c11f85550546395c44e8b85097a09145a142a3970e2d141c18770847f0f7c2748b830bea2eda0b4c0c90fae01645e08afb17ae21745a788d51722165c4ca82451766257411f86bf0d5636aa068c0f104d2255c02c82a301a205a42c58af082d3205c4ab83df0b162e1c5958169081a1b043858db082d3103c5a28b87048a0292068c059045609a4078895705460fbc86c801f05962c9c56f8217082a0eac2de816d048a03440da81688547162c5eb4269835208ac02c82690e0e213c15142698b9603c411580590de221ec13486a902da0fbc2f4918d0db60b741508817109e2bdc5c689f916960f7c2bc82451fe909a60d483ef00b20c1c13482f1109e2bdc5e99137171909a602c8415072218bc1738269119e2f5a183c3ef02fa17a475d8059081e0b741788817109e2d2c5c6824507ba0292178cbe9020e2e4216ec059082a0e44317826905962f0457d86dd169d0b062c982a38f362fa2150cb4f120e2bea134c16d109e2ef44e88af701a22d2a115c05901e2185c0e685d30df6294c4438e9f03de089c72b889d115216ec4298724844f21bc57d41ef9732214c5eb41ed9722214c5bf41d58b960164419889d03aa15e20bac6ed044e367c27540f182ea03c20f3c6bf08aa12b20bac059034618e2078c0f100b206a431c40f180b203c4455889f115218ec31c86171066172c2bc83ab02ea075400a82e7042e1d34360880f245e486c2d48745034e14aa0eac8d510962efc40d8b4c82eb016407888ab113e20cc2e585790156482408281d502ea1aa20eecbd510962f5a0eac05901e222ac44f88330b9615e40559209020a016431d8639075605d407a8e6b03aa203c360874c83ab016431d8639060609fc3d6874d05d21b046ad88110cca19dc474879282eb016431c863b07560c0c2c888130d7e48ac2928457245e398c3c940f190fa16ec4258a5d10122d92066c56d1fbd02960b688ec80b301640d180a480b3029420d805907de0334078816312ae22e403b8afd01ea2b7c2b49137165503c605280cd00b2174c0d480f1161a2c1458a8b0b15ba0a7c587817d0bd2228457f40f1814a06a407881dd01ea05d403f81d483bb076c2618b5316c62b8c14f8b5c83ab02942e983ef06060b740ba832d111216d43cb83790ff2437c36d8b8316762304573417596a6041c5b140f1814a174c18181d501ea03c40ba865a83ab02942e983032286130c38585f703ba2e0c40c8bbc81e30b74078859315ed03c62e591691156227c2bc859313f1033605287c701ea01641f7801f054206ec27185d3072206a432d80f1019a1b52078c39b16c5) (q (ReplayFast.packedGroup 6 0x7aa08cc119023902060d58080823b1b2485387e9217504663ad87dd0d921fd485440c1902e0462040c1950182011c07a81710be2240485b811d0a6a0c6c040411d8be21a1498f83fb0a1e032c02380f50182056c85b866f0f2214ec0b893090103020452940c1832a011c07a811d02be030208ec04701ea04fc85b86eb0d0a0fec2f8804701ea059c08e931f0196161209fc1530183055c529860f091e030205fc015165d02e600a8b9d16920b345b04077802a2ddc5ce838117c101a65b080c7171500660d4804701ea05bc1fb81ab033e01dc1138247003209ec0d682db0dae0a2405f8189237601a48a581f70d4e082200cc227048e01dc0cf804701ea05bc1fb8cbb05b6062c0ad813f0172006432586110dde448c1158ef483170b6c0cf804701ea32ec12383f70e0a448c89f91bb0032192c308818b0dde3bd40b0822b8d8219ca113c077033e03aa104c52b0eb101de61581dd008e03d40b783f70c1e1ecc104807702a604fc05c818b043716bc2bf4209808e03d40b78e6b0f66183c615819f0356051c8c185830a5a3f8c323801516ee2d845ce8be316262e2c5e88bc7102a05b41bd82ef0ece18148b488ab1166237c267831d05e62eea0eec015035607720fdc79703eb00545b08be5162637ac5e341dd973a075e0ee8be280ef160c98487050a7a01da0eac969011d05be0d5816e832b00541a4416f802a2e745f08c2b10ae2f8a023c1a90037067c00a81d503562e740ee8015008e06ac00d819502de2cba0eac1d50356087a0eac0471a46065600a819503560d220cac015008e06ac0f6820882570b7c1d686c102360ec49178786808f06ac0234125824a21244288c5e824b327442b8c60808f00545bb81a9002a052c023884d024a006c5f282e3165d04960a580470036049400a882506c2215c371832d19e618b46144125802a052c023882500360d8442b80591925046e1d68d4e81431afc22b803880b31c8421182df03e9011e00a8be3002a028402c801b023604940cf804703d61ab40ca8c15002a04ac62a41958d5a1742095c0150f4a09bc1258379189a07a416f8238824b016417c801a8237016434290b703d61de437586ad04d1028600a80590036028408d8d4110fe005485583c519e9046e00a801b08e62f92050c0151a1211cc685405980b202840a540c18be205c434290b7263e0c6c0ea40a1802a21445f04059833e00545898be317c22f9402c8107171501661fd85f10c32006e0d5801516c206a40cf8015003607ec02c81ef01822c4c5c5811b169200540b68b9d102a253445880a10435046e00a83a502360fcc59781d109420b943608045050e253c05c40c19a46087a02cc1a9033e07ec00d81ef023604ac10f8059013b00540ee8b9c80b30fcc08d8399024a05c4210916f0f6a02741218129002a20545898b9d17a22f1c0b68601081e0f6c29780d9032a01640eb8bbb059a03045a4421f802a2f8a0fdc01b03da06a400a81fb002a07bc5f182098f122f420fdc32f029507be00a8b7683db00542c78be08037067c00d41d5a2ee070200dc1ab002a006c58940a181b22f1a00dc1ab002a0754050801b03bb21345f241d58142075400d81ab002a2d8440a831f09e22e2a0eac1ab002a006c19780a082d313b40b441bd972616345cc414f810a07ec80e414b802a2e72077c01503522e7200dc015003606ac5b0401b835600545f1801501422c4c0b680ef17ca205c4288be10d0a42dc0f58c2b0ef21bac5a4801b171604cc3d2837b05d9006e00a801b165d03be00a8c2b16920b340a584e301dd052e00a8b4917c20e0400a8483178d04662ea84da81df03145c540d1a2d22f1a050c1a9002a06ac5ce40778232002c2d5404fa29e2c1a00cc3f70172439200ac04f002a185c31c8a5300321e240f784470e39006600a80190f8a2daa02cc16d066d013e0278059069a03bc10580f50b1600545ea885917310166027801500322dac42c8b7b05aa0b1c3d7404f809e01641c4878910f1016600a801904122daa027c2d3002b013c03b839d073e005403b8019116a06f402c887a80ef005400c81a3160500560278015073a0e7c00a88b5009e0c040c685d300b20b0200ac04f0ba6016400c861716fa213c5bc8077002a034203bc1a90032013c02c8b7d109e2de459c895716e6205c2e98b6f0bf62b941df8b70809f01dc02c863b009e0c041f480190c9219ec2c581dc80ef016400c886880b306a402c814b01ea0fbc20d80a105aa01dc0a740a180b2052c05080f48297174c0ea80190712076c8a18b7116062dbc464814a8143016405085670c2e20ba050c0190f12130c5bc859301e9016602c841b04e610a400c80a1167203bc19541d5803214240de40a180b2058c07a80a10032053c1a58782829f162c59540a180320aac07788eb16d22b94581894d1156227c3138b6f043e16445b6405990ce0064463401b8d6a09a200cc0a10032097417c805903aa21b402c80a10032075412e81ed033e0be497981ef039a471485b86850eda04b40f585f102e2207430b82270036053c429886b005a08aa0a7c0ab029e221c36d861717462e5c5ca881709b6165c2968b93005a0a9a113c90109361c720f6c05903aa089c16e81ef1cae227c47f810b05ae028400c825d05f217e413f86bf0b1603d433081ed0542205c4298b97077e) (ReplayFast.packedGroup 6 0xa1c113814b01720344074c84d00ed03460e680d1076e32f409640d18732050420f8245039a0d8c23a837103d21e5c068871503b9034620882a91075027605281f7098e0734143841103460272052c0a504fe03440d880e90456073414981fb064606b40ee84bb0e2a0bd2074c1b10756029413f81f7050e082420b855d043e1a9411380b50dca36143ad811b017d0276149814b039a205c13f822701720084122809d0db60c1410f845b03dd0346052827f045607dc06881b1075603a432d822681a3029413f822b03ee0a1c94585b3215603d411382530511029606880a5050e4894390832d075e16e43d581bf07c61adc8ac81b0814b07dc0688115043e0f9c40a822b026a07bc052814b03ba45a4455889f1cae08e409082ab01ea0c7c14440a5881e0eac0b1865b01ea07741139169048a22ac052889f0512395c1558238826b03440d88111869602fa06ace5721d60712068c0d503de034414381b10756073411581f70ba6087c2ef81dd03ea45a438a87971156227c4c283c91cae02ac11c880b101e1d6c3b7877f0d5a41b40df8197086a089c39d872f0d3d03560d8822b01a20a1c0e680d505960b9c16e822681ab06c40fb822b01a20a1c09a821f07ce177c08880d5044e1bfc0ee815722d202ac8cb40d5836207dc11580d1050e073409a821f07ce177c1d581dd03ea45a438a87971156065c171880a81a306c41498417041204440d881f7030e0a4c10490d9043e177c0e6822b1d1607bc20b83ab03fe085c1db83bb077a089c4958145039622744c18da30792395c08280ab0472179c06a828302ea0344474846106261854270906d067a158a0e5c3b9076e105c3038413115226340c88a5d0252033c1b88d3d0aad061e0d88293041208ac0e68607082607dc14481ff0772061c454898d032229744a68129019e03d42ab870b1119061e0ff83eb03de227472b8239030e04ac05f418784b202fa0bec84d039902de0d480188103055c15f407f86b6084c3d44077843e005603b80810346061c0be807f045607dc11c8287002a07bc05b8e56802b01fc0d18d1904ee0052040c227010222140d481f7034608ac14385d304fe03a631380b7913a22a48b481dc8103089c14481ef035207dc05f816b07ba174c13f83ef074e3b041748287016e09140e68627102e3fd203bc0e9003701dc00c801b01ea0e24529407780ee294c0db85e90472072c3ad81f7029607b4144407783ae01dc144825704721e240f782ef14a6089c0a581f707b205ac20084c301ea1e741ab822b0a1223843318287017203241af86db084a3654040425783ee052c14482570eb6294c0f6c44f03da07ba12bc227029607dc0eb82890c2603241af834f03de02fc0eb807707421fb47cd40e982960a2419381f704ae0de40748d190efa1e2409a845b017e089c6ec8239238209fc064835f0db606b4221842b1f0e008416f828684af052c193825703ed0c9e691801884af05e41b581ef04ae072c2eb875b089e08e212bc2ef064e095c1d680be864f26f430983270471095e1138179080203241af8d9b017e095c3608ea304710dae68c82270efa1e2409a83a51bb208e413f80c906be47040d684431f290d8e30181dc802b00540fa41ed8f120e2411c81ed01e90d8616d91148633121c18c409f8c6e027a068c0d11c110d7e13f80b503ed0cc635f85290d2e1f6c19843598eea336a1a9c48b08fe40321a6c6ad0d6e05ba1a4c5d91a290b1e2a582c6866f010c9194333a2aa11940218166865f0cbc84c849d21350cbe24b849121450cae2dc8622863b121424683e486370ed46614319a07211f481b42bd879a0af212dd24d02a6134a12bc37b05de243c2ec825704b6069a185c5e506e90c1e1d1880e8603012490742fb891a496217cc48d21850bce2bd864d0b910bc68c8875485db069457f420985c20822171c75b152d08261748208800b0f2c002833485bb005c0ee414f85ca053a16bc6ad0d6e1bbc10884ea80ef0b5c529807705b2065216bc14b03ae0dfc144427b84f619e410e42d585f60e9461d42d38952010c93b42a78ffa0a9a163c49711f643f413942c18a6a179440e86090786141c29885c90da20a548c14015802a112a0bdc01502f50a9e00a888a854300544e54289802a2e2a143c01516c109fe00a8bba84e700542cf425d802a1682125c0150b49090e00a85a6847300545e8422b802a2c4a113c0151691082600a8c4283ef005457a41dd802a2f1a0ebc01517c1073600a8be4835b00545d6419f95f2215c57b418b8df2416a0c4c01324d505c610982bb058905be4108823011d03a600a8b9d17160dec5bb406185ca0fe417c80e900c1055e1da9180827f0b943868c8d21b90346165855104c6099c7ba40af897618042ef881502d602bc8b44081859a2332034c6fb0c261fbc1f68ca0803300540408019008e03d40d5819f01a22ddc5ce8b4916262f8c0b681d7002a2054945875d00d104b600a884d17c504760b2881081a30734016c015033e06ac0408019008e03d4016897711ee1d6c5e38b4916262f8c5dd87d3023a260c1b58b60805b00540cf81ab003200b45bb8b4916262f8c5e88bbb0ece1f4c4c188a9023a03445b0411d8102011c07a928b03b900b600a812d005a06ac02380f501021a1424d8805075a059403d8c6a805b011c07a8081005a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ecc838814b02be05ec09580eb013205f45c08c1b19a20314663417d86a60cbc096830f026a04cc60c417b82fa021a0a5c31d028b08f40434141904a00b403b85290d7e02c40a08ea30fc505060b284b4807f03244d48f591ec23d747ab8f49007e3d7a09ec13d09461264806413d9e2e125c78a4115904a00b403b85e501f61cd435686c10e76441c1da84d0807f197401f40b181f61bec08a873c810f2e0462b8c71189202c4608401782f62c246328c33002e30fa016c0870dd61bd4134802d0bca021c39a86ad0382346c17f412190722352086caeb17262cfc5d2802116ad00b60168393010e1bd437582111cce4362016c00f010e1bec0f1802c810f0e6407d80870e0605140db85b112d2023c356823e810f051408680fb010e174c3808cbd076e0ed41dc86bd0282023a043c087027a1de40908268828308441cc82a306de07f4175413d81f6048439e92cb07323764295408781f6048439e810d010e0a1441683b908d1021e04390b70bca003a043c0fb0096048439e90b71d3e441c8c683b90db216fc09e852b029606c40af8141152a021a0a5c52b096648040d8839902820cda09ec0fb220e0f4c1da83b7231a18d4090873d021a42dc74f81e309c614a4231814b05be0e5c21c87bb01ea06940a7807b13522c2409e860102fe2274454890d032505fe5758753030a234c1a4414f876a0edc10c8658829718d4231804b07320bac1dc83b5076e203c3dd80f502960abc97c836c82970324164911b02fe053c0a5417f935205f62c68b2a829f15bc7b58f6f1ee2125c102414b8ade3d2a090c145021a42dc07d86b70e761ab4360808f02960bac09082bb0bca0cac36c414b8d6e1ab40a2808f021a03ec8c6923f05c210c41c985b10ffe10e41e386d8828b1db417f85af10590486175841d049e1b642d8882d220e20143ff83b71a5d043685b810d001d045635686b701f6184c65e876d07721ec2086c0fb0e7e1ab435b85e52596441c3b688050ffe0edc1da83b9011e0dc421c82c500964be207dc0fb021a1ab40f5800e821b209407d8077021a1bd43758268821b42dc00780fb829e1cb437586fb0dea051408a85e51f661c2c07d82b508c605f4086812110560a440d782b32272052a086c31d0bca188c306805700f241c43eb8685100e204406489a901ea08441d6816117020434320840d182104367ae8eff021a3d6a0bec14f028a05f4415811c82fb05142f282910f2903ee0a786fb02fa03ec3bd876d066207020bec145022a12d20a7c145022a3ecc3a392cb0d0e04840a782eb012234aa0a7c5e5220e0f4c1da83b7259604843b68687216e051408a87471d3e188c30685f300ae01e47d9907100d21c2c07a82eb075a203c3cb8d3f02fa04a40ac831d15d626a4584813d1292053c458889d132605fc41d864082fb1c2c1b6861b063a059c57589a9020a05fc44e8b09029f2634454813d13d620ec4004145822a179431180791f661afc36087290e620ad4965868700d204843ff915101ea44e40a5815f02b205120a5c2fb1649051689c843d165504b618c812c826b33145fd8ca319c2008466f412da072120481a41158e5642dc412812d00ee149c7d98529025e26a474f81150ef2118c343812108b61cbc399807b013a354c89c83ad076104b608a877902421cac85b8e9f0e5e1ccc86c84e3025a149c7d98529025e118c4d4809d22720e5c40787970f7603d40d28d03236e46cc0de8775059a37ac5a1412d8e5642dc00741158e56209496580770732376408a41218ef2106208ac613259614aa088c2db0a521afc28886af06b61d1c44984ad151e1bfc235410183562baa074caeb01a22ec458485df102a0d045c080310c1605ac5d28ba716ae12ec8b48605087e22ac59f888f0a5a2c943c28b6d063e147c07a40df82020f42068caeb01a212945ab40d181be2e4c08a8fb3034a41c40748cbf01a103a660f8ca719d210fc67340d1834a0d045c0837b07aa23fc44f8e5716122ea4062825b01e902fe25d835081731de496540a588ce4a3c232409d88fe122c8454071902a068200fc0ab02ad006e0d4800f801e075c00f801b1092073200dc0710035007e00f80768037007c03b81f7001e006c04e8059003e075c0528849039a106c88b80be814b089c0eb828903de0bbc115840b02d6005410f8815109207340ed81dd050e42b48b4401f80b21f1c0e6809d001e007c0eb4059813a003c0eb8059039a029400fc849043e0fbc00f80be814b212403b405980b207bc038c1110139016607a801b001e07dc038822b01ea075c0838289014a0a1c02c80be814b07740eb821f0ec6177c07a858f04720c0c11582a122d202bc455827f113e1e3423681ac80e3003c0eb801b0456041c0388288813b06c400dc00f0346027400d8194813b003c0eb80a50f8e03d404e858f037608e2052c1a3001e294a04ec1a30296003c0eb8857043d01c60dd87c7047201862c780f4801f02940d180a5001e018403880b9039901c62d9826500e20c3405f4061814a050404e800f07f2107c37e91070b5a067405f81d3029e018204ec09d0296087c0be87a3014902760d180a4801f07dc11380a502d6003c28482650f460a1c1448077102a068c0a580c70a2a07ba007c0a5013a034400780be81a3073405281a3017303a40a5409d814a027413f81a3039a) (ReplayFast.packedGroup 6 0x15cc28d41e3a5a2078c21741eb8e9e0bf20f1c697033505063ad87650ec22dac0a08ba083c3010c05241dd8b5e00ca0ebc56f1fdd074e2b78f6c839b0b0c89c41cb80861194015c5e10055071e0c190628113062c04441c58ade3d9a0e1c56f0ada41020dfc183211506f623d8272836f11ec12541b388f6090a0d8c47b08f100fe24c803e835b146401f41a98b3600fa0d1c445007d068624f803e833b165401f41978b1a00fa0cac48d007d064e245803e8317121401f4187890200fa0c1c47f007d05fe251803e829f08bc0a7407f85b601fa0bec3cf057905ee202922882df0a6c1784163876e0c920a5c2e5031500161de8004828b19ac16941418616003a09ec28f001d04d6838800e8263177c0c1412d8c0e17f2008c16f002104ae3358384824b00fc17d915105f1006600c88c50c1e0494311872f0f66203c0ad8458824b183c3d9821a822b124401f401983e2058c0d8820b02c60062086d107038620b2085c7ad0cf103b62b7856d206100be131865f052e0b4446c88d712ce03b401741038a6a49bc2e441018fce2c5203dc07b096e00fa07dc46d007d03c60b480f481df03bc5f58be710a22e82077c0ef17d221345cf40ef9092215c5d140e9824a326c62e884d193103765918b3110a22cd202cc4b5063a00fa028c6e902e1006e03d803e802b110c01f400f802a006c529800f00a20b6400d8195002b003c7358058801f0374028800f04160162007c015001e06a40ca40dd839a003c00a821f109a03ba02cc059016f011c07a4051816e003a01fc03f00a22e4a068c8ab113e26141e48829017302ac27c40778dfe149c9214051835e06b201fc03f035a00c40d6810100a22ebc03b8857176101de03b8b57080606b45d2817900a22ebc21485e51f662cfc08682cd0c3a1b6c1c0910707ea2db2028c03f00a206b403b81a501d102c63608306813b1bbc38c8742807f00fc5d94077807e2ecc25281ac807f213401f8bb080d3149c37f879e80a306ac0d6403f802e21445d740358fda1fdc3f090ba805b118c93b88bd0a4500762d78d1a802f209401680770bca050400b83ad006a1ab440191f3259620c439a81c1003a188a01ac017075a01a40a08825005a01dc7d99071035605940b080c9007e159c12d803500a204f404e8b2b15be042c06e409d813a3e7c24c8f0a813b0b1c2518f0680a320940168077028201a401f825b006a03ec2b38fb30356032400b815b02c205941d681a50fae2e044d480511821021e0e092ca80a3092c49e896100a23d647b08f5d0cae19f43504051849624fc44080510262021c7278f0a810f092c49e835c80a33dbc1638f6a807f00b4412807720e2005c1d580f5034a05040d5803f01a20eb4043403f904a00b403b801707560eb40348fb302c205940a081a5007e0ad43bd8a431d3e15841da83b90e7247e417c8009224637dc89c403f80f600d623191910171005e0348141104a00b403b85e5034a3ecc83880fb035e06ac01f86b70d5a1b0412f80c9002e03c428b84f50e6a1cec08a84632596441c08180b10eb61db43ff88450972023c0258035013a01449844035a27203ac0628035211a423c839904f1fa209ac2864035a27200d426c877508862f0c06c8fd2806b44e4639812b006a04841a8412b86b2332c6698cc9089e2fe2078c069002e2094016807703563ecc064803f0d821ab435b81af028217940d2907101f601e431182b501ea16e423180b103821cdc3b6850110621e5c1da83b914aa44e407880c50b1a061a078cf8909223e1a058c5e501e101a60a08825005a01dc4de852700d2148a00bc017007e1ab435b8825005a01dc0d581af02823ecc2f280fb019226a404e86230b7202c439b80f1a596441c3b683b90dcd02c6412802d00ee05040d7803f002e06ac7d980c91352027415a80f501a22e042f281a520e203ec280886310620f4c0a5409d904a00b403b80f50d823ecc39a873b022a4b2c89c87ff0ada3e4a00bc825005a01dc0a081ab01a200fc3608fb3035e069403c81152272005a01fc825005a01dc0d581af028217940d28fb320e203ec751922f1022203c3bc80b10a4e0324231812b013a04a40a9815900f626a407880f50992051c375804b220e1cfc073805107a60784107817f007e227458487b90c8103c62b385a90a724af40a2409d904a00b403b880f10221de409581411d4602c429384630c3e06ac7d9922f035e069483880fb025a03d42d4813502ce03c439c8559010e027487082c281e3209403b85e51f66441c1e9817b01e205f20c3c1b3170e11dc5cc40f18b1a03c40998b8682fb03145858b0d15ba2c1c0e38b0e82f72e044d4814b82fe2274454894d161104d60af8f4d00f60512096c825005a01dc2f280fb09921bac88383b90db216fc2c0412b897e08a2078c48b08fe40da062c841161502760789139013902c6412802d00ee20443bc880f245e3a8c0d581af028206947d9907101f601e405887450e7a015c07a85a908c61b6c09580c5052603ac175817b025a04d4112807a826b0cbc07a814b02be02641a9830f026a04cc581417b85260432095c53902b24af40a540c581f61d14412802d00ee20443bc8fb320e203140f08f4d1db5031607d873d0db61d141658141104a00b403b88110ef23a8c0588463101e01e491780570b5206bc07a81ab034a)) (q (ReplayFast.packedGroup 6 0x5ee0c6817a834f2274454817b8506467a010c107001e149c28b80b300422b8c5ad8775166e177425d91cf025a228c5b289270bca2412059c72524960e32010c021132e2bbc5708ae722d2120c059837f01972be400b8af6804308ac01080cb1686080c5e540cb887e2d3407d80f50032215c5a54021801e08ac2f284bf220e032c36d87c3004203d407d8b4280e305b45da8b9516b22bb41358b8322d20f6445588a9164e227c47e817b22da2d040d3842d16de01c41bf8135977e04d45de417b972a3ecc1728bbf102a0f24055814b051a43743778b6f052a0c7c07a40c7820e003c3058527018e0d0407f817b176a2e545ac8bbd033207c20bdc51702f63ecc0f780bf16aa2d8c42b8b6483df2e5c5e48857179505ee28b852704e609d409740c78a2e003c2938273020e05b411581ef02f6032413a812f1b6e188414080bf172e2e145a18203018e00845e5825316e10a06007860b223e0ed441f85170456149c0f78b5b166e12ec096828116ca114425f80ca82f708ac0078fb302f62d545ad8b6505020a0e00c885716c50a0607d80f482f7003c7d985170456149c0f780bf17962e5c5c2881504fe03d4300831f026625345b88b2902f622ac17283a1020a227c2d1824884ff006413bc857179107be5da8b9516b206645a080fb01ea00640f78bbc84eb1dd405a80bf168509ce5768ae3017e2bba135cbb501b22d620a6c7350299004662c801084d344bc6ae42658356003a121c193048507d687a81f484c7426401f8f2a84af095c8584063a14a018a12fc827174109760ca81831e6d096e0c1908284b3060c0ca8f2e84af00fc79f42538db64422127c1951e69092e0c981951e8509160ca81831e65090e0c190b2847f0f641eb8ae0825b17743138343025908e60ca81831e4106fe0c981be845f08ac29541d5843a0752115c529001d089e2a98d04844b15b4468421b8ada086a10fc30f201d086e2b78fba842f064c7d240818c4a091c040420f83063c1a105c19303163f72104c18303263f6a0a3c147249904de7a881871ea5043e0c981831f3d026e20e89eb1292033c0948050812f0fc461e405d970e2f5c1378b728077152c01d865f036a0174079825d127224dc496889110ca498c229923b021e025c04d9221026e135c18483150af2102c4524205840a068408a8f20840b3c8c01f908883ff062c0ca8f2283ef226c0db41f583ea12ac2539053209e059482682a71fee07fc0fa84ab20a6059482687fd094e413c34082a71fee055480b81b700ca07da0ffc56f02aa405a0fac1650326414c0c581810306413c33f804311ba410c0a284e10d1a391482681ff20ae07d407a82051a0e0d1c2be9016840b064c829818b0302060c8278043028a2374821904d0ff6150412e925f126d07fe3cb856d1b1e03d20fac56f03e907f600e803283f71ff434081b703ef4b8c0d841b38a92217c87e81b283eb056480b41f1968207be0078fb303db215c5df41eb83d607b414e8297204d07b67da82991f7107ae812902f054a3eda070c56f01c1078e2948078820f06bc00740b9977a2d2c3728be680c3204440781eb0e89011e007860901ea02e4007860b01de01845cc800f0c1203d40238527173e16e437d8a1b033901865cf800f0c120182023c00f0c1203d40f78047020d04b605a86e509bd044616d815706c1041e5ca811115d21774007860901ea182c5d18b9709761834583881702da041c5cc8521113a03bc7d9838c820f003c30580ef001e044457485dd173e1e247d98b3d016a003c5b5860901ea182c5d187990c1a2c1c5cb85791bd6041c44e8b5516fe04b45914111801e182405b40b983de011e007860d160e182407a8047173202e40998b7f0e1e0e64088852702ea490c25781e30e7a117c3a186ad106a09d415d8c368223003c5cb8b95097602e400b8ba10bbe1834583860b1746205c0b6860901ea17cc08883c9113a15ac4794111972a005c5d085df001e1834583860901ea02e40998b7f0732011c5cc85ad0b6e02d459e8111265e0b5c0a6c6ef04d104460078b97008e2e64387860b17461834583814d02220a4c38a80d901d63f9430f81e282232cf4088800e829b2cf40078b97172a12ec0238b990e1e182407a860b1746183458384d50aea04465aa861f00fd02e600b8ba101722dac1f385df02f2003c0238b990c1a2c1c3058ba30826182407a8b970be616dc4d78e29245222ac4588105113e248c4c2899325a210bc1e4875b015620a436d84af172a0e3425d80af09aa2d5416d8111110502e602384cb1731011e007860901ea15040238ae9002e2e841f3861f0bb214bc3068b070c162e8c209881702da2e5c2f98197029a38a491488ab1166153444f8985099e0f2441480b91729053635f8017001e187c30480f5172e182c5d1860d160e04cc2b88b7f1bd60e645aa8dd90fb6053405041e3801e182407a870b0c162e8c3068b07081a2dfc5cb85b703e21c3c0f687971bd62d5438d821303c6058436f41f1801e1834583860b1746182407a8b97173e1e646f58b550e361c7c27f80ee83db003c30480f50e16182c5d1860d160e10345bf8b97002e1c3c5d081df16aa07b46f541df8e361c7c109828103bd07b6007860d160e05b430480f5172e17cc2dc85e10e4a22ac459889f03da2e5427d80ab079207be0238ae883db) (q (ReplayFast.packedGroup 6 0x9ae2bb800e84af442c0074253885e003a034c069001d007600e800e805b00b400740a5814a003a11fc505001d01e603c800e817702ec00741438286003a117d2b7001d089e965800e831f063c00740318062003a110c329001d083627b800e80af015c007412f825e003a103d243001d07f6291800e83db151400741dd9f66003a0edc609001d07062f0800e8377182c00741af8c1a003a0d5c527001d0696311800e8337188400741998c3e003a0cbc5e3001d05e60bf81871e4101ae035800e80fb01f4007414f868e2c820a4c0b515d104f640e881f01dd006e259801a826b108c15841218a7a00ca058d0a1214e0b1c8044087a1223e1c090908e807700ec12b4021801e06bc0a487c70042194c73585850f92021c077405b83fa003a01dc1a1022a3cda010c00f0292182477980211cd6052401d838b072a143c98f91f30b0a066c00d403b804239ac0a481672626006c01d873503f900ee30486690b0a16043e0838f0b5e0432010c6091cd605240ee86230b0a49343e0805b00421b3439a810c80431824291805b029205942c287c90f8249340d5860903ba188c0af81a50f8e39ac2b38333016207040108fb30f22143c12183b7076a032433b836d026a171c870803b039e031466680d7039100ee09b8193038e3e5c6d58f5d1f3e369c7b787fb0075016e0a4860902ca16042e185c10b7e16143e487c1249a06ac0ee862302be06943e38e6b221a0e3c113878f0c6a19bc17b8c030486149c1da83f100b604d42e390e100e2072405c86e5199a2c5c0c6805e826b1c9c6b2814f0e7d02c61fa802080e301c40838b9480e301c45b780b1109a214409a40b180e22dbc0078bc101620d042108bbd027a07b2058cbc104ca02c2038c07104ca2bb2038c107172a05e40388bb710a2163c14f8bc101ea1f1c5c1407182f2041c5ca8857177e21445e0807103762e0a0bccbbd02f2005c5df4179977a05e45e08107260905e60078341035602c65c18aed00e306e4585817b001e01c402b8bbe80e3041c5ca81b9001e12945ac8b0b102a215c5de801901ea0c7c5b7807101622c9a038c1b91616003c2528b59081e041c0bc833f032e0ed41e08070832f041c5ca81b91616003c2528b590c16447c3858719176a06648b48b4111562c9c44f83c910ae02ac5de814b045106460cb819d17a504a614581c881c71b0416f852700c3038c03040c78392003c063837f0802182442b852302522fac5df84a5040e1872094c00f0c12148c0e484290356031c1bf8401034a076c46a8bc116322f34469861d0c0a227459a91b3115206444f18129019e21dc19041db801e01e4160838902f62c3c14f8b02818f003c5c88857171e076c03c80c7034a2c120e4c107167a2d2c0e48107034603d45a5800f0bca2cf430481a50c462bfc428817b169d068e0d181071679068e5a581a30393215c5a641b9834a003a0d1c1a316722d2c3c481c883472d2c007838103462cec3ce82ef06ae0bb20d1cb4b10ae21442c78b4d169e06ec5a240f7801e03dc0a3c17b034a031209cc4c7025b003c25280f791aa041c0698b3c8197032c00740d381a6003a06bc0d700be02d4117817b11aa041c0698ae881af08bc02f817b11aa041c5ca80d390a2032e0e7809b909a063202fc0c9045e04bc02f8bb501361cec1618221164d026e115809b0e7e124c065409b845e08ac09c405f845e04bc064810702f608ac28b82530976017c57d8ba3169e1774469812d11462fac49385e509be1b6c88383b507720b14164873b01ed017e0bd8107045e04bc12980d301ae0324115805f01361cec09cc2df01f6032c07a8201028e4bd207bc20d0086032e2898fa3030e3eaa04dc5131f1d017e0bd8107045e04bc12984bb0456145c16582c300be2ba459e838d0bba04b44518ba1124e2264135405f845e04bc16582c302f6041c12984bb0c0a08fc02f884d10a2032a02fc413102e08bc083817b02da08ac28b85dd11a6227445188a911e606e44938e2901ee137426f81a30db6219444b826b01de1cfc0b286b700be1a5419f809b027109ae00b92cb0e7e19a4110845c84a72f340f8cb97109a21445e58017179107be0c98f9e839f3ecc00b89f881b32e1406c8b52817f2c9c5948b35163a167405f41a796c6151c5e4418d977e2be405a8b4c82f7031c07fc4a5001d031e00781ab003d00862f281ce803f041c007860b0a4e05b411580c70e16447c41f80ff076a0f041ff807100423ecc00f8725172e2ba45d088ab116618142ee83e7113e146c0c280fb0a5a02ac07a858908a21ef48998581043a05640ab873b0035007e0bd800f0c16031c385883f01fe447c1da8527020e0f041ff807100423ecc115801f17962be48b488ab1666227c17288d301f602ac07a814b04e2055a00fc17b001e182c063870b01fe08ac00f8b8501f603d400c88571719007e007860b107e03fc88f83b50a4e041c1e083ff00e20084115818d034e03d422887bd043a09fc8b488ab113e215c57b8b3111a60b9400f41a781f609da0c6c797001e08ac05d80190f5603d410e847701f62dc43868b2882f7003c30580c70e1620fc07f911f076a149c08383c107fe01c40108fb302da06341158ae316aa2d6c5b285dd0c0a12ec40a81a70bd6234c08280ab0b1244cc0bd88ab111e14b442b8b6300324b4407a852f16b9) (ReplayFast.packedGroup 6 0x3c7c793828b0856098459e40ab8e621b0400781d505d502a60ca81931e89029e65081fc814b060c7ce40958452050a045c183049d00fe0bc908b007e3c92042d1510402016203ec1ad00e101960cb81a503b6016c032807783fa1b0403b85b904ae01be132924480cb019402d8067803a057c1394065832203d202dc18b04b100e62b7902880531a4c39d801d00fa03d4014818b044a06540ac8f4080670b6c08040298d261cec00e807d004f15b407a40258326060c84d400f811e084c4614007862e087a000c05b00ce00e40ac8271028a010c0b2815f0ace000400380852606254419d8193209641fc187854d16e5001e7f58fff00ca07ec0c9400180b605640148039006614ec2e185c10b0a09c40a2800f008605940af856701b601b40848d6506d2024c012833f1cd6093404a88bf0676001c3fe8681036e24dc8bf81b10002019401384372042195403740279fd2009c7f940078ace001c8088ffd0fea00de1888b78800f001c80f906f00ca03cc3fa81f6800f0c3c003903d0fea1534677400780ca03cc0da8037000d016e0ac803900b6019c01c8159005209c40a28165004204240c9907880cf056401c8271028a05940af8067010a062c0c981e10356428a042c15900b600e2033c68f00ce056401c8567010a06c448d891f225a232c0db87d70fea1ff42b28271028a161481e867503c64432042c03902b200a41388145008605940af802103264c0c4a8833b029e3fc480f92712079016e253805a80df15343f882690379018e2d881a4808b0a0c59940398072011411584ac808b056401c80330b5e076c25581a480730564019853b0b7e16bc2c2815f005205940dc810703b6008408480390d26069439a873b0e5e438416180630032005c35b87ff0992075436c80fd2272011412d81f50165018e01985af03b616140d28693064205ec57e404d8326062c0c190ae8073057c01c81590052008408481650ace060c0c9907d21360d1481b40398306064c806402984d602440108085011605640b2815f04ca06e408380a5009a01bc0538811101e1edc0698025005202f401c81bf0e721ccc025403983060b2c408880f0f6e02f412881d9003200e405582490d3a031446a80cf14ba22ac44f80f7071900e60ed803904f603240f74039809611340974029901e00cc2e085bf002e05dc3db879710221d6c0ed810b00321f5c03d80391d06194431a8677048602c40f482190f4206fc39f8293049a0ae40ae80df015209540558063005203dc167402991b2236c898895d022a00a401b81132019045683181138d021a8a031c11500c60b3c46c9131024e061c0e3406382261d7c031411382262dca08ac071002a2bc2031c063022700540384063970e0bbc1bd835511ca227c46f88d300c614ca07bc42b0326426a069c159001d02c60c181932136403481b906320fa0d1c25840a78d8201be026809100420214045815903b601bc35d86b10e6a1cbc0078321004a012c3b4406f80de01340cd815f0122022c052807b004205640b282650372029c0ee80c9016204fc0a381dd03b616141908e930d3620b439c85588163077406481db039e04bc07b80c105be48942ac81f90641029e037804d02be024404580a500f6059408385670f1e034c05386f301621ce40df80d588562e7a069c15f0122022c052807b00de1e3c026802102b2059413281b9020e159c0538585006614ec06086f30e6643a405881bf02f610ac61340c18e7e0b9416f80c913f203da053c15f0122022c052816503061fdc3fd909a80df01340af8091011605640b282650372041c053806f04ea029403d813502f603ba037c0a500f609d406a844d019227e4097806f01ed029e03880850116044c012816502be0014026819b0122029403d802102b209940dc81db0db6034c39a8739022a03244fc80f7162a27e4064851702f6029c02f8136814f05dc05385c90a5a2f4c5e480c117d103de0758101026d034e038804d02be024404580a500f60084042815902ca09940dc81070e6a1ce408a80c9026a05ec09f88d501ee02d605a80d315d104fe3fd8e38826b06a458741158df209e40e883f1027e30bc19a84490f410356116833b071e1612063c84d11a902ce6278c51109a311a03dc53504e500ee01d804d82b2016a01dc03b009a01ac140404d80f600ec3388079031a1b6c13281db00b207f4361806b034a00742bf804d056e443419d8adf16662c7c06a8b2a813b2ccc5988857164501ee01d818d03b607f403591910d7e1f8a01dc18d020e01ec39b803b0d7e1b04102809d08562c8a04ec263022a0684794403b80f601ac39487370cce01e4083826501661b0c010820501de050c3b4809d026a443401d80c7173e05045cc40c78392041c0778837033e0b340638b628167076c03d81fd00d61ca439b866700f206e4083826501de050c3b4809d026a1144886913901661b1a0c6c15b00b502ce06480b303663e42059c9f9031a031442b80b283673e1c78287ed03650a160598b068507213459a428183b607f48c8427f8fda1fdc7f0404d809a13ba13bc18b03064262090c18b03064222007c121001d038e071800e828f051c00741cf839e003a13ad109001d07860f0800e80ef01dc00741e383c6003a019c033001d00ae015800e8397072c0074273a5a2003a138d24d001d)))) (q (q (ReplayFast.packedGroup 6 0xc01c8029006a001c3588037031606040ff826103921ca40ee86ff02de0874077812b01b6050a01cc089025100de01a8029000e000407a8003046608b433f8145006205640af801f01da3ec41308cd9039100d60148007000600dc01c822d24ce08cc01a40398316085a01bc18b032a3c2201ac007000203d4001823702b2062c0e94029800e013402d8277046600a2017c18b014900a6090800101ea067406a4007800e00a403e8b288053000c00ac20d006203ba003c003000203d40038015041a00c407440158372005402c815f005d0056000920f249e002c00483370d261a5434880290a72242c072800f80560332003c00101ea013402d815902be089434986c70cda19a470a8181000e2c7a001c00f000601340af8015005f00740e540158006000405b800f009a06e4702820b007a23bc00a803523f600bc01b8100805f003c00a803d000601344778001016e06e4702803523f600bc01bc2db0e8d00be00780030002013447780b7002a00f40dc8e05006a47ec0ee8031005e082a01ac0930416000407a81b9033a09b4080402f90022124406401382b2057c0b281c31f620cec08c803701c1000e007803d000646d4032800f007a000c00080b70026024c08380c901ea12540518f85044600540af80fb007a46d411a82770d761ac4116802f0e521c3468b402f807a46d413b81d5012e345a001c00f000619fc0334003801e00540008031005e000c0af801e805f13cc0324003801e056400a800f005e041c00080f5000603b2017c2330052493c10340038002003c0dc8e050062131c01e8d1d002a05941b980f5043605a400180dd045a0264017803880570674080402182c2056c112801f81b603e200cc6950d620732007c00100b623bc07a801f0062012402c91b509ca005405b81fd020e03bc0ee86130186003c34880290e85003e077877303ba016c02c866b02e6003c025873103fe46cc02381a310a20b345b14015800202dc0158019004207f402c86c1002900860378061004100ae009801f01a600f404980218d82013200fc05b0602016200cc06903fa00560188017020e001602280468003076c0fe8265000201e400f802b01fe01ec002810700d500160008079003e140c0029151005608040dc846501fe466413f8009004200d48e49191044e01ec14d9133002a08ec08f8019107a1cf4406817b161e0314321808680d7080489c82eb024900ae0008079003e140c8a880050042118c00a87eb0069007e083802b00d606e400a8071039201d407f84c3003e2c0458b8b0704062b7203ac107002a04f401581c900e201d405a85cc80eb01e401580c90a6a000400a802103b603cc05e400580f200540008075037201ac0158b15019227e4097817b017a001406f40758402140c14d84632322009c11380b902962cc2015c535000201e400a802103b602740ed8535038205f40359133262619d40159311001616241dd83bd0a3a040c1798270800b000403c93130a6a005401081db0442038c03a815b0009037e0008079262614d400a802103b607cc06f80f3a306038e989802b00163b1431e8693098a154c0c98da881bf000400a84c3022e0dda05ec53503b6027612981530b01021e787817f1f5901ee8c8829b226605bc18d8019a2421ccc0424001810e000404e8735003200540ed819b00f61b34416810d0ea21d3c2bf407b803200540ed807b0cd20e3c3a4878a80f701e400a809d0e6a009c12e88270fda2f9a00cc07b0246070429a855b002a01e401081db0032460c273874f0d26130c3e6401980f609c40aa801a802b00540008107002e09ac00c807904e2056c03189f6802b005c135801900f20054281811b020e27da00ac015010f000400d403b97421b9459e4015800200ec401809d0e6a01e439d81070e5e1adc35686c104d601c40ed8265002e00640ad801502164c2400781d5019244e4043403b80f2041c1358071002e006401d8015032a3ca200ac01517322f544268bd6807701e4010809d020e1b040418d9903721cbc39a86b70d5a099413580bd007649bc215800f03aa0a1205ec7ff017902fe05f8afc817b027439a8079004e041c00b803b04ba10ac12f409d80f2000402d40838c622c8a01dc1db21a21adc1358079007600fc09240638d82203c00d9133047a090416f8f1c807f1ab439d8063015500ee03c803b23221cd439c803e80f3041c04186c30d7e08ac03c809c81070004115805880db02f403e810703e10186083804302ca01840a28951102101860b280d304d603d40fe804302b2117c26580df0bde024c72a81e500da018407083730c62011a030c16501be057c00e82530ede1d6c0fe84cb0a82099413580f5035e17cc00b8197045e1ffc030820b0596011c071880100fe084c0418bf10e7a1b6c0ba875f17d6177c4148989131621cc43a8da3085a0c3c0988c2281c7005c42680fb1901037e0fe81af002e065c11786c101c603ac105880d1002213402340db8a6e1d3c12940d38086080490784670efe0472067c9a5162d02f603e8bcc800f001c80340b3855a0b6c16483fd06c902c619c833b07e203f2013c195004e062c79e4027832a06ac058824b048a09f4786866b2266454478f8027100647f41188f27051609840e440278006088401340b184963cb4083824504fa3c340d591330e76) (q (ReplayFast.packedGroup 5 0x91c02988f50fc9004e07d8bc8800f000407a4005800203d400380050002000c05b81ab0372004c0838165004a06745cf842b037e1ce439980c1031243840878209006627e2009c01b000e001400080030356010c89984670cea027c009401b8372001c002800301fe05ec07581650056333458a40078372000c0d5801b2266001401180a9000e000407a80290f321e74016816902f62c12016c843072a03ac7ec81ed100100a60d580710002145c58a817b01e22fa442181a68047001c000800301ea006c00281ab004605ec0ce8b14804744cc04f87cf070a210c1ca8c1302cd001e001800515fa041c0bd80dc800b000400181ab002e0014003881100364c4c33a816708ce06e408380630a7213c44fb4021802a04cc4f4401596fe2e3c4268b90800f000407a83ad01f62ca2002c165000606ac408800500863eba002c001004a005c07a81070372001400380fb172d004603881491679001e0018001016e06ac21581bf05ca0b7c06480eb021e08240a380c71019001600180010372041c0cc80f5016e06ac0c490e104120014003873904860044088801501f62c3200ac017101a05ec400884d11e22e5a008c01705d648940d580710076033c02f80d70271001e0018001016e041c0dc800521c208240d581890fae05640cc922f1022203c0df873f0cde001c89c8afd244a035c59e805f01962352003c001002e03d410e814d01761a6c0408afd101a200406c884d026607ac5aa4005a1c208240d58189245e2044407872b0e661a5c0df800502c60a2c0ab8023008200448c54005835644e457e812f01ae04b2001c007000a01840268007000a01840018001005e059413b80770d6e1ab4360815f02b206e408380f5016e25b401080150d82438435b80ad163e0264145830f0e521bbc0eb809500d9008636086b70e620084322809500da08943ff8211011a02c404140218e6e1adc35680ab0b7200fa00ac3f105aa023c10e8716800b001c00b810700b21b0400a8031000a07f200fc84d169900560038059020e016c3608017010a070411f822f0009003e35b86ad0d820d3400b807306ce077c15d80b30589001e003816500b6016400781bb006206940e09150801f001c0b2805900b6000407a800f22a201b4010400f820e000c0074007820e000c00a8006801f083407740078052003c02c8043006a001c00080f5016e000c233814b033a27e2007c029000e000407a80030cd600dc39b82df005a06e40e080eb034a06ec650812b00da007c0074037800e1ac40148003000200dc981913300621b8401c82550cca048c00f87768073000c01480372266029c37f81c8806f) (ReplayFast.packedGroup 4 0x2bec58c85df080a03bc35f81fd074a30e46ec922f0eb6034458c89490b7608540104013909a00460048b3280170024599800b000600c411580110026215c0f38be880272134008c1070019003e4248b9e8017041c005800d808e07f2005c003037200c40048001016e041c07780a106f20e64067801500ba002c57d8beb0a162df2005c84d04de2dea004c0030456041c00b805701ba0016001822b0122161a001c00101ea0674001800503560044907800b22a206e400480e70e761cd48c3913304fa0a2c006867f025619ac000872f016e145c00986c10a860064083801b02a20aac3878399003e446c007401f858602fa00dc167100603b200cc6c10e761cbc083801900361e0489c401b8d821c3c89c841d02e100460ce81950002000c002873b0e5e02dc0d581b900261b0400880eb003606240458239003e0a74011401f83063c4a00dc1b9000606540098011000a1b040cc80010e761cbc39a80b70356145c00d8157223e02fa00dc107227208e40ac896d0389004600286b70d5a1b0400b81b9020e000c0cc80010e761cbc39a80b70356489400d801f05860444008815902ca358420e80508023083c46a809b0021007e8709123004e08e41078267004a235400f8010804b0a2c45d8e76804706ac39d872f0e6a2c7400dc13b0192))) (q (ReplayFast.packedGroup 3 0x17ac082800d0022004c5eb8b4f0382157c077875b0ede122403f8b7d015e2d9a009c1bb031e2caa008cbcd178606ec0c7400d8c0205b4455889f1166000c29788571cae146c0068bc916e20e943ad8dd8801f002c0388001016e000c0838ae9008e05ac0078ba30372063c5838b990c0214bc00888b30a362e5a008cb0701fe1c92007c003020e011c00080b715d201c4004822b001e1afc0dc818f173200441cc87e2801b0f9c0b585db001900462978b07082617fc41b83e702d6176c010804f245222ac2a6800d913e26142208185099a20a2005c107001a00440058003037200c40048001016e08ac08383db0026) (q (ReplayFast.packedGroup 2 0x25340098afb172216ec07786bf07323764917875b00fe2d3c46a9194802718044f1894d002603fc42b86d2802703fc27880d8802306e457e400d83722bf4300816d116620540058071000202dc001800d15f62bbc4b88012801b000c115801d102a003c1ed8405115605b402a889f001601c400481070c4e) (ReplayFast.packedGroup 1 0x7000a0024599800f109a00340dc800f001601c40048001016e000c11581070022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37018 : (runProg 6 (evenMask 217) (s37018,get4 s37018 0) p37018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h35 h44 h64 h72 h76 h80 h99 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s37018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3082,Z7228,(R u1 Z3 1)⟩,⟨Z979,Z4216,Z979,Z979⟩,⟨(R u29 Z1554 29),Z5146,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6186,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3359,Z7625,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1134,Z4542,Z1134,Z1134⟩,⟨(R u35 Z1821 35),(R (R Z5395 u20 20) u103 103),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6464,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3616,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1304,(R (R Z4770 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u35 Z1978 35),Z5732,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2777,Z6715,Z2777,Z2777⟩⟩,⟨⟨(R Z693 u16 16),Z3868,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1426,(R (R Z4839 u8 8) u72 72),Z1426,Z1426⟩,⟨(R (R Z2237 u99 99) u108 108),Z6022,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z2987,Z6965,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 (R u93 Z3150 93) 109),Z7317,(R u65 Z31 65)⟩,⟨Z1025,(R Z4288 u20 20),Z1025,Z1025⟩,⟨(R u93 Z1592 93),Z5244,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2476 80),Z6228,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3454,Z7694,(R u65 Z226 65)⟩,⟨Z1161,Z4586,Z1161,Z1161⟩,⟨Z1837,(R Z5423 u103 103),Z1837,Z1837⟩,⟨(R Z2649 u56 56),Z6512,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u76 Z500 76),Z3671,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1335,(R (R (R Z4787 u8 8) u20 20) u72 72),Z1335,Z1335⟩,⟨(R (R Z2053 u8 8) u56 56),Z5773,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2822 120),Z6819,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z3988 u8 8) u20 20) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u76 Z1453 76),(R (R Z4857 u8 8) u72 72),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6064,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3015,Z6996,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3259 u128 128),Z7395,(R u65 Z64 65)⟩,⟨Z1041,(R Z4338 u103 103),Z1041,Z1041⟩,⟨Z1712,(R (R Z5332 u20 20) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2513 113),Z6288,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z293,Z3498,Z293,Z293⟩,⟨Z1196,Z4684,Z1196,Z1196⟩,⟨(R u109 Z1906 109),Z5479,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2672 120),Z6562,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u76 Z544 76),Z3733,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1362,(R (R Z4804 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2136,Z5868,Z2136,Z2136⟩,⟨(R u120 Z2889 120),Z6861,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6096,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3041,Z7085,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3318,Z7523,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1107,Z4462,Z1107,Z1107⟩,⟨Z1756,(R Z5372 u20 20),Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z6412,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z3566,Z340,Z340⟩,⟨(R u120 Z1236 120),(R (R Z4753 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1951,Z5589,Z1951,Z1951⟩,⟨Z2751,Z6664,Z2751,Z2751⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z3799,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1395,(R (R Z4821 u8 8) u72 72),Z1395,Z1395⟩,⟨(R Z2186 u108 108),Z5982,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2958,Z6913,Z2958,Z2958⟩⟩,⟨⟨Z931,Z4130,Z931,Z931⟩,⟨(R u29 Z1507 29),(R (R Z4895 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z6132,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z7160,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3100 u128 128),Z7245,(R u65 Z19 65)⟩,⟨Z985,(R Z4254 u20 20),Z985,Z985⟩,⟨(R u29 Z1564 29),Z5156,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z6194,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z177,Z3382,Z7644,Z177⟩,⟨Z1143,Z4550,Z1143,Z1143⟩,⟨(R u35 Z1825 35),(R Z5401 u20 20),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u49 Z2588 49),Z6476,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z466,Z3632,Z466,Z466⟩,⟨Z1315,(R (R Z4774 u8 8) u72 72),Z1315,Z1315⟩,⟨Z1987,Z5745,Z1987,Z1987⟩,⟨Z2785,Z6723,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z708 80),Z3878,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z4843 u8 8) u72 72),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2241 u99 99),Z6036,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2991,Z6974,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3183,Z7330,(R u1 Z36 1)⟩,⟨Z1029,(R Z4296 u20 20),Z1029,Z1029⟩,⟨Z1606,Z5304,Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z6246,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z244,Z3460,Z7721,Z244⟩,⟨Z1170,Z4602,Z1170,Z1170⟩,⟨Z1860,Z5434,Z1860,Z1860⟩,⟨(R (R Z2653 u20 20) u56 56),Z6520,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z512,Z3679,Z512,Z512⟩,⟨Z1347,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),Z1347,Z1347⟩,⟨(R u120 Z2073 120),Z5787,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2867 120),Z6829,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z3996 u8 8) u72 72),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1457,(R (R Z4861 u8 8) u72 72),Z1457,Z1457⟩,⟨(R u45 Z2300 45),Z6078,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3023,Z7022,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3265 64),Z7493,(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z4360,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1730,(R Z5342 u20 20),Z1730,Z1730⟩,⟨(R u113 Z2517 113),Z6358,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3505,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1200,Z4702,Z1200,Z1200⟩,⟨Z1925,Z5512,Z1925,Z1925⟩,⟨Z2681,Z6610,Z2681,Z2681⟩⟩,⟨⟨(R u76 Z548 76),Z3739,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1369,(R (R Z4808 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u44 Z2150 44),Z5935,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2893,Z6884,Z2893,Z2893⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4028 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1494 93),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6108,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3045,Z7092,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3324,Z7542,(R u65 Z115 65)⟩,⟨Z1112,Z4494,Z1112,Z1112⟩,⟨Z1762,(R Z5376 u20 20),Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6428,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3581,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u120 Z1245 120),(R (R Z4757 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1962,(R Z5609 u103 103),Z1962,Z1962⟩,⟨(R Z2757 u56 56),Z6676,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z618,Z3813,Z618,Z618⟩,⟨Z1404,(R (R Z4826 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u44 (R u35 Z2191 35) 44),Z5990,(R u44 (R u35 Z2191 35) 44),(R u44 (R u35 Z2191 35) 44)⟩,⟨Z2968,Z6921,Z2968,Z2968⟩⟩,⟨⟨Z936,Z4152,Z936,Z936⟩,⟨(R u93 Z1527 93),(R (R Z4902 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z6148,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u44 Z3062 44),Z7174,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3104 u108 108) u128 128),Z7280,(R u65 Z23 65)⟩,⟨Z1017,(R Z4272 u20 20),Z1017,Z1017⟩,⟨(R u29 Z1568 29),(R Z5198 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z6210,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u76 Z187 76),Z3413,Z7650,(R u76 Z187 76)⟩,⟨Z1147,(R Z4558 u103 103),Z1147,Z1147⟩,⟨(R u44 Z1829 44),(R Z5407 u20 20),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2602 113),Z6484,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3639,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1322,(R (R Z4778 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u35 Z1995 35),Z5752,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2803,Z6729,Z2803,Z2803⟩⟩,⟨⟨(R Z747 u16 16),Z3884,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u76 Z1445 76),(R (R Z4848 u8 8) u72 72),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 Z2247 44),Z6052,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2996,Z6979,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3207 u128 128),Z7341,(R u1 Z40 1)⟩,⟨Z1033,(R Z4308 u20 20),Z1033,Z1033⟩,⟨(R u80 Z1640 80),(R Z5316 u20 20),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6262,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z265,Z3465,Z7745,Z265⟩,⟨Z1181,(R Z4640 u103 103),Z1181,Z1181⟩,⟨(R Z1867 u99 99),Z5454,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u120 Z2661 120),Z6540,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z529,Z3689,Z529,Z529⟩,⟨Z1351,(R (R (R Z4796 u8 8) u20 20) u72 72),Z1351,Z1351⟩,⟨(R u45 Z2095 45),(R Z5825 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2873 120),Z6842,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4006 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1477 29),(R (R Z4866 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6082,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3030,Z7039,Z3030,Z3030⟩⟩⟩,⟨⟨⟨Z87,(R u64 Z3271 64),Z7504,Z87⟩,⟨(R u93 Z1088 93),Z4384,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1736 u33 33),(R Z5351 u20 20),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2522,Z6372,Z2522,Z2522⟩⟩,⟨⟨Z314,Z3531,Z314,Z314⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z4722,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1936,Z5532,Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z6620,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z564,Z3765,Z564,Z564⟩,⟨Z1380,(R (R Z4813 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2156,Z5960,Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z6891,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z920,(R (R Z4037 u8 8) u72 72),Z920,Z920⟩,⟨(R u93 Z1499 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),Z6118,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3049,Z7108,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3335,Z7559,(R u65 Z126 65)⟩,⟨Z1119,(R Z4522 u103 103),Z1119,Z1119⟩,⟨(R u35 Z1783 35),(R Z5381 u20 20),(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u113 Z2554 113),Z6436,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z406,Z3589,Z406,Z406⟩,⟨(R u29 Z1260 29),(R (R Z4761 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1968,Z5660,Z1968,Z1968⟩,⟨Z2768,Z6682,Z2768,Z2768⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3830,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1409,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1409,Z1409⟩,⟨(R u44 Z2199 44),Z6006,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2976,Z6928,Z2976,Z2976⟩⟩,⟨⟨(R Z960 u20 20),Z4186,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1531 93),(R Z5087 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),Z6158,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u44 Z3066 44),Z7182,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u45 (R u29 Z3124 29) 45),Z7309,(R u65 Z27 65)⟩,⟨Z1021,(R Z4280 u20 20),Z1021,Z1021⟩,⟨(R u93 Z1582 93),Z5222,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u44 Z2440 44),Z6218,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨(R u1 Z201 1),Z3427,Z7689,(R u1 Z201 1)⟩,⟨Z1155,Z4568,Z1155,Z1155⟩,⟨(R u44 Z1833 44),(R Z5415 u20 20),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2614 113),Z6496,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3645,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1328,(R (R Z4783 u8 8) u72 72),Z1328,Z1328⟩,⟨Z2031,Z5756,Z2031,Z2031⟩,⟨(R u120 Z2815 120),Z6766,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z767,(R (R Z3978 u8 8) u72 72),Z767,Z767⟩,⟨(R u76 Z1449 76),(R (R Z4852 u8 8) u72 72),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u44 Z2254 44),Z6058,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3005,Z6987,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3216 64),Z7371,(R u1 Z44 1)⟩,⟨Z1037,Z4316,Z1037,Z1037⟩,⟨(R Z1654 u128 128),(R Z5320 u20 20),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2509 113),Z6274,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z281,Z3491,Z7835,Z281⟩,⟨Z1192,Z4664,Z1192,Z1192⟩,⟨Z1871,Z5466,Z1871,Z1871⟩,⟨(R u120 Z2666 120),Z6552,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z536 u12 12),Z3726,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1356,(R (R Z4800 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z5854,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2882 120),Z6846,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4012 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1486 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6088,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3034,Z7064,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3280 64),Z7512,(R u1 Z91 1)⟩,⟨Z1099,Z4416,Z1099,Z1099⟩,⟨Z1751,(R (R Z5365 u20 20) u103 103),Z1751,Z1751⟩,⟨(R u49 Z2526 49),Z6402,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z320,Z3546,Z320,Z320⟩,⟨Z1229,Z4730,Z1229,Z1229⟩,⟨Z1943,Z5545,Z1943,Z1943⟩,⟨Z2731,Z6656,Z2731,Z2731⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z3793,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1386,(R (R Z4817 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2182,Z5968,Z2182,Z2182⟩,⟨Z2942,Z6907,Z2942,Z2942⟩⟩,⟨⟨Z924,(R (R Z4044 u8 8) u72 72),Z924,Z924⟩,⟨(R u29 Z1503 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z6126,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3053 64),Z7126,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3352,Z7582,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1128,Z4530,Z1128,Z1128⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5388 u20 20),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2558 113),Z6452,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z429,Z3596,Z429,Z429⟩,⟨(R u93 Z1286 93),(R (R Z4766 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,Z5706,Z1973,Z1973⟩,⟨(R u120 Z2773 120),Z6696,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z671,Z3854,Z671,Z671⟩,⟨Z1413,(R (R Z4835 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u35 Z2209 35),Z6014,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z2983,Z6953,Z2983,Z2983⟩⟩,⟨⟨Z969,Z4196,Z969,Z969⟩,⟨(R u93 Z1535 93),Z5106,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),Z6172,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3070 64),Z7205,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3087,Z7235,(R u1 Z5 1)⟩,⟨Z980,Z4226,Z980,Z980⟩,⟨(R u29 Z1555 29),Z5148,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2396 45),Z6188,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3366,Z7633,(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1138,Z4544,Z1138,Z1138⟩,⟨(R u35 Z1822 35),(R (R Z5396 u20 20) u103 103),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u49 Z2579 49),Z6470,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3618,Z455,Z455⟩,⟨Z1307,(R (R Z4771 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u35 Z1982 35),Z5735,(R u35 Z1982 35),(R u35 Z1982 35)⟩,⟨Z2778,Z6718,Z2778,Z2778⟩⟩,⟨⟨(R Z694 u16 16),Z3873,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z4840 u8 8) u72 72),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R Z2238 u108 108),Z6024,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2988,Z6966,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 (R u93 Z3151 93) 109),Z7318,(R u65 Z32 65)⟩,⟨Z1026,(R Z4289 u20 20),Z1026,Z1026⟩,⟨(R u93 Z1594 93),Z5246,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6238,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3455,Z7706,(R u65 Z227 65)⟩,⟨Z1165,Z4588,Z1165,Z1165⟩,⟨(R u44 Z1838 44),Z5431,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2650 u20 20) u56 56),Z6514,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u76 Z501 76),Z3672,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1341,(R (R (R Z4788 u8 8) u20 20) u72 72),Z1341,Z1341⟩,⟨(R (R Z2055 u8 8) u56 56),Z5774,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2828,Z6821,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z3990 u8 8) u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1454,(R (R Z4858 u8 8) u72 72),Z1454,Z1454⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6070,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3017,Z6997,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3260 u128 128),Z7489,(R u65 Z65 65)⟩,⟨Z1042,(R Z4340 u103 103),Z1042,Z1042⟩,⟨Z1723,(R Z5335 u20 20),Z1723,Z1723⟩,⟨(R u113 Z2514 113),Z6350,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3500,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1197,Z4692,Z1197,Z1197⟩,⟨(R u109 Z1917 109),(R Z5482 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2673 120),Z6564,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u76 Z545 76),Z3735,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1365,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1365,Z1365⟩,⟨(R u44 Z2138 44),Z5872,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6869,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4022 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6102,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,Z7087,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3319,Z7525,(R u1 Z102 1)⟩,⟨Z1108,Z4470,Z1108,Z1108⟩,⟨Z1759,(R Z5373 u20 20),Z1759,Z1759⟩,⟨(R u49 Z2531 49),Z6418,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z343,Z3572,Z343,Z343⟩,⟨Z1238,(R (R Z4754 u8 8) u72 72),Z1238,Z1238⟩,⟨Z1953,Z5598,Z1953,Z1953⟩,⟨Z2753,Z6666,Z2753,Z2753⟩⟩,⟨⟨(R u76 Z605 76),Z3800,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1396,(R (R Z4823 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2187,Z5984,Z2187,Z2187⟩,⟨Z2959,Z6918,Z2959,Z2959⟩⟩,⟨⟨Z932,Z4134,Z932,Z932⟩,⟨(R u29 Z1508 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),Z6138,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3059 64),Z7161,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3101 u108 108) u128 128),Z7249,(R u65 Z20 65)⟩,⟨Z986,(R Z4256 u20 20),Z986,Z986⟩,⟨(R u29 Z1565 29),Z5175,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),Z6196,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u76 Z181 76),Z3384,Z7646,(R u76 Z181 76)⟩,⟨Z1144,Z4552,Z1144,Z1144⟩,⟨(R u44 (R u35 Z1826 35) 44),(R Z5402 u20 20),(R u44 (R u35 Z1826 35) 44),(R u44 (R u35 Z1826 35) 44)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6478,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z478,Z3633,Z478,Z478⟩,⟨Z1316,(R (R Z4775 u8 8) u72 72),Z1316,Z1316⟩,⟨(R u35 Z1989 35),Z5746,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2787,Z6725,Z2787,Z2787⟩⟩,⟨⟨Z722,Z3879,Z722,Z722⟩,⟨(R u76 Z1442 76),(R (R Z4844 u8 8) u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2243 44),Z6038,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2993,Z6976,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3202,Z7332,(R u1 Z37 1)⟩,⟨Z1030,(R Z4302 u20 20),Z1030,Z1030⟩,⟨(R u64 Z1624 64),Z5305,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2494 49),Z6248,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z247,Z3462,Z7725,Z247⟩,⟨Z1172,Z4604,Z1172,Z1172⟩,⟨Z1863,Z5436,Z1863,Z1863⟩,⟨(R (R Z2654 u20 20) u56 56),Z6524,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z524,Z3682,Z524,Z524⟩,⟨Z1348,(R (R (R Z4792 u8 8) u20 20) u72 72),Z1348,Z1348⟩,⟨(R (R Z2078 u72 72) u103 103),Z5808,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2869 120),Z6831,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z3998 u8 8) u72 72),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u76 Z1458 76),(R (R Z4862 u8 8) u72 72),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2312 45),Z6079,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3026,Z7023,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3267 64),Z7495,(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z4362,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1733 u33 33),(R Z5345 u20 20),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2518 113),Z6362,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z298,Z3506,Z298,Z298⟩,⟨Z1201,Z4704,Z1201,Z1201⟩,⟨Z1931,Z5523,Z1931,Z1931⟩,⟨(R u49 Z2682 49),Z6612,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z550,Z3741,Z550,Z550⟩,⟨Z1370,(R (R Z4810 u8 8) u72 72),Z1370,Z1370⟩,⟨(R u44 Z2151 44),Z5954,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u49 Z2895 49),Z6885,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4029 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1495 93),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6113,Z2329,Z2329⟩,⟨Z3046,Z7093,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,Z7543,(R u65 Z116 65)⟩,⟨Z1114,Z4504,Z1114,Z1114⟩,⟨Z1763,(R Z5377 u20 20),Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6430,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3582,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1248 u72 72),(R (R Z4758 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1963,Z5616,Z1963,Z1963⟩,⟨(R u120 Z2762 120),Z6678,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3816,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1406,(R (R Z4827 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u44 Z2193 44),Z5992,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2970,Z6922,Z2970,Z2970⟩⟩,⟨⟨(R Z957 u20 20),(R Z4158 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1528 93),(R (R Z4903 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),Z6150,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3063 64),Z7175,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3105,Z7285,(R u65 Z24 65)⟩,⟨Z1018,(R Z4273 u20 20),Z1018,Z1018⟩,⟨(R u29 Z1569 29),(R (R Z5200 u20 20) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2424 109),Z6212,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3417,Z7662,(R Z190 u72 72)⟩,⟨Z1148,Z4564,Z1148,Z1148⟩,⟨Z1830,(R Z5409 u20 20),Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z6486,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z488 76),Z3641,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1323,(R (R Z4779 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u35 Z1996 35),(R Z5753 u103 103),(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2805,Z6738,Z2805,Z2805⟩⟩,⟨⟨(R Z748 u16 16),Z3885,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1446,(R (R Z4849 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u44 Z2248 44),Z6054,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2997,Z6980,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3208 u128 128),Z7351,(R u1 Z41 1)⟩,⟨Z1034,(R Z4310 u20 20),Z1034,Z1034⟩,⟨(R u80 Z1644 80),(R Z5317 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2506 113),Z6264,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z266,Z3467,Z7754,Z266⟩,⟨Z1184,Z4652,Z1184,Z1184⟩,⟨(R (R Z1868 u99 99) u108 108),Z5462,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2662,Z6546,Z2662,Z2662⟩⟩,⟨⟨Z531,Z3690,Z531,Z531⟩,⟨Z1353,(R (R (R Z4797 u8 8) u20 20) u72 72),Z1353,Z1353⟩,⟨(R u45 Z2096 45),Z5840,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2876 120),Z6843,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z830,(R (R Z4008 u8 8) u72 72),Z830,Z830⟩,⟨(R u29 Z1483 29),(R (R Z4867 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z6084,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3031,Z7054,Z3031,Z3031⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3274 64),Z7506,Z88⟩,⟨Z1091,Z4386,Z1091,Z1091⟩,⟨(R Z1737 u33 33),(R Z5357 u20 20),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2523 49),Z6378,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z315,Z3540,Z315,Z315⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z4724,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1937,Z5533,Z1937,Z1937⟩,⟨(R u113 Z2714 113),Z6622,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z3767,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1381,(R (R Z4814 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2170,Z5962,Z2170,Z2170⟩,⟨(R u113 Z2928 113),Z6895,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z921,(R (R Z4038 u8 8) u72 72),Z921,Z921⟩,⟨Z1500,(R (R Z4886 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z6120,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3050,Z7113,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3337,Z7568,(R u65 Z128 65)⟩,⟨Z1120,(R Z4524 u103 103),Z1120,Z1120⟩,⟨(R u35 (R Z1786 u33 33) 35),(R (R Z5382 u20 20) u103 103),(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R u113 Z2555 113),Z6440,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3591,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1261 29),(R (R Z4762 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1969,Z5699,Z1969,Z1969⟩,⟨Z2770,Z6683,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3837,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1410,(R (R Z4831 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u35 Z2203 35),Z6008,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z2978,Z6947,Z2978,Z2978⟩⟩,⟨⟨Z962,Z4188,Z962,Z962⟩,⟨(R u93 Z1532 93),Z5092,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z6162,Z2382,Z2382⟩,⟨Z3067,Z7185,Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3125 29) 45),Z7310,(R u65 Z28 65)⟩,⟨Z1022,(R (R Z4282 u20 20) u103 103),Z1022,Z1022⟩,⟨(R u93 Z1583 93),Z5225,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u44 Z2446 44),Z6220,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨(R u1 Z206 1),Z3430,Z7691,(R u1 Z206 1)⟩,⟨Z1156,Z4578,Z1156,Z1156⟩,⟨Z1834,(R Z5416 u20 20),Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6502,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z497 76),Z3647,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1329,(R (R (R Z4784 u8 8) u20 20) u72 72),Z1329,Z1329⟩,⟨Z2032,(R Z5762 u103 103),Z2032,Z2032⟩,⟨(R u120 Z2817 120),Z6796,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z768,(R (R Z3982 u8 8) u72 72),Z768,Z768⟩,⟨Z1450,(R (R Z4853 u8 8) u72 72),Z1450,Z1450⟩,⟨(R u44 Z2256 44),Z6059,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3006,Z6989,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3237,Z7375,(R u1 Z45 1)⟩,⟨Z1038,Z4330,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5321 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z6278,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z282,Z3493,Z7840,Z282⟩,⟨Z1193,Z4672,Z1193,Z1193⟩,⟨(R u45 Z1873 45),Z5474,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2667 120),Z6554,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z538,Z3729,Z538,Z538⟩,⟨Z1357,(R (R Z4801 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z5861,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2885 120),Z6857,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4014 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1487 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6090,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3035,Z7066,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R u64 Z3283 64),Z7514,(R u35 (R u1 Z92 1) 35)⟩,⟨Z1101,Z4426,Z1101,Z1101⟩,⟨Z1753,(R Z5368 u20 20),Z1753,Z1753⟩,⟨(R u49 Z2527 49),Z6404,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3547,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u120 Z1231 120),Z4732,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1945,Z5552,Z1945,Z1945⟩,⟨Z2734,Z6658,Z2734,Z2734⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z3794,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1388,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z5974,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2946,Z6909,Z2946,Z2946⟩⟩,⟨⟨Z926,(R (R Z4046 u8 8) u72 72),Z926,Z926⟩,⟨(R u29 Z1504 29),(R (R Z4891 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z6127,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3054,Z7131,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3353,Z7589,(R (R Z163 u8 8) u12 12)⟩,⟨Z1131,Z4532,Z1131,Z1131⟩,⟨Z1818,(R Z5389 u20 20),Z1818,Z1818⟩,⟨Z2575,Z6454,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z434 65),Z3613,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),(R (R Z4767 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z5710,Z1974,Z1974⟩,⟨(R u120 Z2774 120),Z6704,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z688,Z3855,Z688,Z688⟩,⟨Z1414,(R (R Z4836 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2231,Z6016,Z2231,Z2231⟩,⟨Z2984,Z6954,Z2984,Z2984⟩⟩,⟨⟨Z970,Z4206,Z970,Z970⟩,⟨(R u93 Z1536 93),Z5115,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2386 45),Z6178,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z7207,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3093,Z7238,(R u1 Z9 1)⟩,⟨Z983,Z4230,Z983,Z983⟩,⟨(R u29 Z1556 29),Z5150,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),Z6190,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u76 Z175 76),Z3373,Z7638,(R u76 Z175 76)⟩,⟨Z1140,Z4546,Z1140,Z1140⟩,⟨(R u44 (R u35 Z1823 35) 44),(R Z5397 u20 20),(R u44 (R u35 Z1823 35) 44),(R u44 (R u35 Z1823 35) 44)⟩,⟨(R u49 Z2586 49),Z6472,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z459,Z3619,Z459,Z459⟩,⟨Z1309,(R (R Z4772 u8 8) u72 72),Z1309,Z1309⟩,⟨(R u35 Z1983 35),Z5740,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2779,Z6719,Z2779,Z2779⟩⟩,⟨⟨(R Z695 u16 16),Z3874,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R (R Z4841 u8 8) u72 72) u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6030,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z2989,Z6971,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3158,Z7320,(R u65 Z34 65)⟩,⟨Z1027,(R Z4292 u20 20),Z1027,Z1027⟩,⟨(R u93 Z1595 93),Z5257,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6242,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3456,Z7709,(R u65 Z232 65)⟩,⟨Z1167,(R Z4590 u103 103),Z1167,Z1167⟩,⟨Z1856,Z5432,Z1856,Z1856⟩,⟨(R (R Z2651 u20 20) u56 56),Z6516,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z504,Z3674,Z504,Z504⟩,⟨Z1342,(R (R (R Z4789 u8 8) u20 20) u72 72),Z1342,Z1342⟩,⟨(R u120 Z2068 120),Z5780,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2831,Z6823,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z3992 u8 8) u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u76 Z1455 76),(R (R Z4859 u8 8) u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6072,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3018,Z7010,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3261 u128 128),Z7490,(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z4350,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1725,(R Z5338 u20 20),Z1725,Z1725⟩,⟨(R u113 Z2515 113),Z6354,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3501,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1198,Z4698,Z1198,Z1198⟩,⟨(R Z1920 u103 103),Z5509,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2674,Z6606,Z2674,Z2674⟩⟩,⟨⟨(R u76 Z546 76),Z3737,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1366,(R (R Z4806 u8 8) u72 72),Z1366,Z1366⟩,⟨(R u44 Z2140 44),Z5874,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R u120 Z2891 120) u128 128),Z6872,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z883,(R (R Z4025 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1492 93),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6104,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,Z7089,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3320,Z7540,(R u35 (R u1 Z103 1) 35)⟩,⟨Z1110,Z4476,Z1110,Z1110⟩,⟨Z1760,(R (R Z5374 u20 20) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2532 49),Z6420,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3574,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u120 Z1240 120),(R (R Z4755 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1957,Z5606,Z1957,Z1957⟩,⟨Z2754,Z6668,Z2754,Z2754⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z3806,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1400,(R (R Z4824 u8 8) u72 72),Z1400,Z1400⟩,⟨(R Z2188 u108 108),Z5986,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2962,Z6919,Z2962,Z2962⟩⟩,⟨⟨Z933,Z4136,Z933,Z933⟩,⟨(R u29 Z1509 29),(R (R Z4897 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z6140,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u44 Z3060 44),Z7163,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3102 u108 108),Z7251,(R u65 Z21 65)⟩,⟨Z988,(R Z4265 u20 20),Z988,Z988⟩,⟨(R u29 Z1566 29),Z5176,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),Z6202,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3385,Z7647,(R u76 Z182 76)⟩,⟨Z1145,Z4553,Z1145,Z1145⟩,⟨(R u44 (R u35 Z1827 35) 44),(R Z5403 u20 20),(R u44 (R u35 Z1827 35) 44),(R u44 (R u35 Z1827 35) 44)⟩,⟨(R u49 Z2590 49),Z6480,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z480 u12 12),Z3635,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1317,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1317,Z1317⟩,⟨(R u35 Z1990 35),Z5750,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2801,Z6726,Z2801,Z2801⟩⟩,⟨⟨Z724,Z3880,Z724,Z724⟩,⟨Z1443,(R (R Z4846 u8 8) u72 72),Z1443,Z1443⟩,⟨(R u44 Z2244 44),Z6046,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2994,Z6977,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3205 u128 128),Z7333,(R u1 Z38 1)⟩,⟨Z1031,(R Z4304 u20 20),Z1031,Z1031⟩,⟨(R Z1627 u16 16),(R Z5313 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2495 49),Z6252,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z255,Z3463,Z7730,Z255⟩,⟨Z1175,Z4612,Z1175,Z1175⟩,⟨(R (R Z1865 u99 99) u108 108),Z5441,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u120 Z2659 120),Z6528,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z525,Z3684,Z525,Z525⟩,⟨Z1349,(R (R (R Z4793 u8 8) u20 20) u72 72),Z1349,Z1349⟩,⟨Z2083,Z5809,Z2083,Z2083⟩,⟨(R u120 Z2870 120),Z6834,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4002 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u76 Z1459 76),(R (R Z4863 u8 8) u72 72),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2313 109),Z6080,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3028,Z7024,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3268 64),Z7501,(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z4378,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1734 u33 33),(R Z5347 u20 20),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2519 113),Z6369,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3527,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1203,Z4706,Z1203,Z1203⟩,⟨Z1934,(R Z5524 u103 103),Z1934,Z1934⟩,⟨Z2705,Z6614,Z2705,Z2705⟩⟩,⟨⟨Z555,Z3756,Z555,Z555⟩,⟨Z1374,(R (R Z4811 u8 8) u72 72),Z1374,Z1374⟩,⟨(R u44 Z2152 44),Z5956,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2916,Z6887,Z2916,Z2916⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4030 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1496 93),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z6114,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3047,Z7104,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,Z7544,(R u65 Z117 65)⟩,⟨Z1116,Z4512,Z1116,Z1116⟩,⟨(R u35 Z1770 35),(R Z5379 u20 20),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u113 Z2552 113),Z6432,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3585,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1254,(R (R Z4759 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1966,Z5618,Z1966,Z1966⟩,⟨(R u120 Z2763 120),Z6680,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3818,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1407,(R (R Z4828 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u44 (R u35 Z2197 35) 44),Z5998,(R u44 (R u35 Z2197 35) 44),(R u44 (R u35 Z2197 35) 44)⟩,⟨Z2973,Z6924,Z2973,Z2973⟩⟩,⟨⟨(R Z958 u20 20),Z4170,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1529 93),(R Z5073 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),Z6154,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z7176,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3115 29) 45),Z7307,(R u65 Z25 65)⟩,⟨Z1019,(R Z4274 u20 20),Z1019,Z1019⟩,⟨(R u93 Z1580 93),(R Z5203 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2433 u103 103),Z6214,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z194,Z3422,Z7680,Z194⟩,⟨Z1149,Z4565,Z1149,Z1149⟩,⟨Z1831,(R Z5410 u20 20),Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z6488,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z489 76),Z3642,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1324,(R (R Z4781 u8 8) u72 72),Z1324,Z1324⟩,⟨Z2001,Z5754,Z2001,Z2001⟩,⟨Z2807,Z6754,Z2807,Z2807⟩⟩,⟨⟨Z750,Z3889,Z750,Z750⟩,⟨(R u76 Z1447 76),(R (R Z4850 u8 8) u72 72),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u44 Z2250 44),Z6055,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2998,Z6982,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3209,Z7354,(R u1 Z42 1)⟩,⟨Z1035,(R Z4312 u20 20),Z1035,Z1035⟩,⟨(R u80 Z1646 80),(R Z5318 u20 20),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2507 113),Z6270,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3488,Z7761,Z267⟩,⟨Z1186,Z4654,Z1186,Z1186⟩,⟨(R (R Z1869 u99 99) u108 108),Z5464,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2663,Z6548,Z2663,Z2663⟩⟩,⟨⟨(R Z533 u12 12),Z3691,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1354,(R (R (R Z4798 u8 8) u20 20) u72 72),Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z5841,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2878 120),Z6844,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4009 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1484 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6086,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3032,Z7055,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3276 64),Z7509,(R u1 Z89 1)⟩,⟨Z1095,Z4388,Z1095,Z1095⟩,⟨Z1749,(R Z5358 u20 20),Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z6382,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z317,Z3542,Z317,Z317⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z4726,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1940,Z5541,Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6624,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z593 76),Z3773,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1382,(R (R Z4815 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2179,Z5964,Z2179,Z2179⟩,⟨(R u113 Z2934 113),Z6896,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z922,(R (R Z4040 u8 8) u72 72),Z922,Z922⟩,⟨(R u29 Z1501 29),(R (R Z4887 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z6122,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3051,Z7116,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3339,Z7576,(R Z139 u99 99)⟩,⟨Z1124,Z4526,Z1124,Z1124⟩,⟨(R u35 (R Z1787 u33 33) 35),(R Z5383 u20 20),(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u113 Z2556 113),Z6444,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3594,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1266 29),(R (R Z4763 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1971,Z5700,Z1971,Z1971⟩,⟨(R u120 Z2771 120),Z6684,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3843,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1411,(R (R Z4832 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2205,Z6010,Z2205,Z2205⟩,⟨Z2979,Z6948,Z2979,Z2979⟩⟩,⟨⟨Z967,(R Z4190 u20 20),Z967,Z967⟩,⟨(R u93 Z1533 93),Z5093,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6164,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u44 Z3068 44),Z7202,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u109 (R u93 Z3141 93) 109),Z7312,(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4284 u20 20) u103 103),Z1023,Z1023⟩,⟨(R u93 Z1590 93),(R Z5227 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6222,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩⟩,⟨⟨Z218,Z3451,Z7692,Z218⟩,⟨Z1158,Z4580,Z1158,Z1158⟩,⟨(R u44 Z1835 44),(R Z5417 u20 20),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2626 u99 99),Z6504,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u76 Z498 76),Z3649,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1330,(R (R (R Z4785 u8 8) u20 20) u72 72),Z1330,Z1330⟩,⟨Z2041,Z5768,Z2041,Z2041⟩,⟨(R u120 Z2818 120),Z6798,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z776,(R (R (R Z3985 u8 8) u20 20) u72 72),Z776,Z776⟩,⟨(R u76 Z1451 76),(R (R Z4854 u8 8) u72 72),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 Z2259 44),Z6060,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3009,Z6993,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3255,Z7385,(R u65 Z62 65)⟩,⟨Z1039,Z4334,Z1039,Z1039⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5328 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6280,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,Z3495,Z7844,Z283⟩,⟨Z1194,Z4674,Z1194,Z1194⟩,⟨(R u45 Z1886 45),Z5476,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2669,Z6556,Z2669,Z2669⟩⟩,⟨⟨(R u76 Z541 76),Z3730,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1359,(R (R Z4802 u8 8) u72 72),Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z5866,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6858,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4016 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1488 93),(R (R Z4873 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6092,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3037,Z7082,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 (R Z3286 u56 56) 64),Z7516,(R u1 Z99 1)⟩,⟨Z1102,Z4432,Z1102,Z1102⟩,⟨Z1754,(R Z5370 u20 20),Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z6408,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3550,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1232,(R (R Z4751 u8 8) u72 72),Z1232,Z1232⟩,⟨Z1946,(R Z5560 u103 103),Z1946,Z1946⟩,⟨Z2742,Z6660,Z2742,Z2742⟩⟩,⟨⟨(R u76 Z599 76),Z3795,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1391,(R (R Z4819 u8 8) u72 72),Z1391,Z1391⟩,⟨(R Z2184 u108 108),Z5978,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2952,Z6911,Z2952,Z2952⟩⟩,⟨⟨Z927,(R (R Z4048 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1505 29),(R (R Z4892 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z6128,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u44 Z3055 44),Z7146,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3355,Z7591,(R (R Z164 u8 8) u20 20)⟩,⟨Z1132,Z4534,Z1132,Z1132⟩,⟨(R u35 Z1819 35),(R (R Z5391 u20 20) u103 103),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u49 Z2576 49),Z6456,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3614,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z4768 u8 8) u20 20) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z5714,Z1975,Z1975⟩,⟨(R u120 Z2775 120),Z6713,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z689,Z3861,Z689,Z689⟩,⟨Z1417,(R (R Z4837 u8 8) u72 72),Z1417,Z1417⟩,⟨Z2234,Z6018,Z2234,Z2234⟩,⟨Z2985,Z6956,Z2985,Z2985⟩⟩,⟨⟨Z971,Z4210,Z971,Z971⟩,⟨Z1552,Z5120,Z1552,Z1552⟩,⟨(R u45 Z2393 45),Z6182,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u44 Z3072 44),Z7209,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z3099 u108 108) u128 128),Z7240,(R (R u1 Z18 1) u33 33)⟩,⟨Z984,Z4234,Z984,Z984⟩,⟨(R u29 Z1557 29),Z5154,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),Z6192,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u76 Z176 76),Z3375,Z7640,(R u76 Z176 76)⟩,⟨Z1142,Z4548,Z1142,Z1142⟩,⟨(R u35 Z1824 35),(R Z5400 u20 20),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6474,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z465,Z3620,Z465,Z465⟩,⟨Z1310,(R (R Z4773 u8 8) u72 72),Z1310,Z1310⟩,⟨(R u35 Z1984 35),Z5744,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2780,Z6721,Z2780,Z2780⟩⟩,⟨⟨Z696,Z3875,Z696,Z696⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z4842 u8 8) u72 72),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6034,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z2990,Z6972,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3169 64),Z7328,Z35⟩,⟨Z1028,(R Z4294 u20 20),Z1028,Z1028⟩,⟨Z1604,Z5265,Z1604,Z1604⟩,⟨(R u49 Z2491 49),Z6244,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3458,Z7720,(R u65 Z233 65)⟩,⟨Z1169,(R Z4592 u103 103),Z1169,Z1169⟩,⟨Z1857,Z5433,Z1857,Z1857⟩,⟨(R Z2652 u20 20),Z6518,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z510,Z3675,Z510,Z510⟩,⟨Z1344,(R (R (R Z4790 u8 8) u20 20) u72 72),Z1344,Z1344⟩,⟨(R u120 Z2070 120),Z5786,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2839 u103 103),Z6824,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z3994 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u76 Z1456 76),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6077,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3020,Z7011,Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3263,Z7491,(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z4358,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1729,(R Z5341 u20 20),Z1729,Z1729⟩,⟨(R u113 Z2516 113),Z6356,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3503,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1199,Z4700,Z1199,Z1199⟩,⟨Z1924,Z5511,Z1924,Z1924⟩,⟨Z2678,Z6608,Z2678,Z2678⟩⟩,⟨⟨(R u76 Z547 76),Z3738,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1368,(R (R Z4807 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2146,Z5899,Z2146,Z2146⟩,⟨(R (R u120 Z2892 120) u128 128),Z6876,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z900,(R (R Z4026 u8 8) u72 72),Z900,Z900⟩,⟨(R u93 Z1493 93),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6106,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3044,Z7091,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3323,Z7541,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1111,Z4492,Z1111,Z1111⟩,⟨Z1761,(R Z5375 u20 20),Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z6426,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3575,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u120 Z1242 120),(R (R Z4756 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1960,Z5608,Z1960,Z1960⟩,⟨(R Z2756 u56 56),Z6674,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3811,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1403,(R (R Z4825 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2189,Z5988,Z2189,Z2189⟩,⟨Z2965,Z6920,Z2965,Z2965⟩⟩,⟨⟨Z934,Z4146,Z934,Z934⟩,⟨(R u29 Z1510 29),(R (R Z4901 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),Z6146,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3061,Z7165,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3103 u108 108) u128 128),Z7269,(R u65 Z22 65)⟩,⟨Z1016,(R Z4270 u20 20),Z1016,Z1016⟩,⟨(R u29 Z1567 29),(R Z5193 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z6204,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z183,Z3410,Z7648,Z183⟩,⟨Z1146,Z4556,Z1146,Z1146⟩,⟨(R u35 Z1828 35),(R Z5405 u20 20),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6482,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3637,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1321,(R (R Z4777 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u35 Z1994 35),Z5751,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨Z2802,Z6728,Z2802,Z2802⟩⟩,⟨⟨(R Z745 u16 16),Z3881,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1444,(R (R Z4847 u8 8) u72 72),Z1444,Z1444⟩,⟨(R u44 Z2245 44),Z6050,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2995,Z6978,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3206 u128 128),Z7339,(R u1 Z39 1)⟩,⟨Z1032,(R Z4306 u20 20),Z1032,Z1032⟩,⟨(R u80 Z1638 80),(R Z5314 u20 20),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2498 49),Z6256,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z256,Z3464,Z7742,Z256⟩,⟨Z1180,(R Z4632 u103 103),Z1180,Z1180⟩,⟨(R (R Z1866 u99 99) u108 108),Z5445,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u120 Z2660 120),Z6538,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z528,Z3688,Z528,Z528⟩,⟨Z1350,(R (R (R Z4794 u8 8) u20 20) u72 72),Z1350,Z1350⟩,⟨(R u45 Z2084 45),Z5810,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2872 120),Z6840,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4005 u8 8) u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1461,(R (R Z4865 u8 8) u72 72),Z1461,Z1461⟩,⟨(R u109 Z2314 109),Z6081,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3029,Z7029,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3270 64),Z7502,(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z4382,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1735 u33 33),(R Z5350 u20 20),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2521 113),Z6371,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3528,Z300,Z300⟩,⟨(R (R Z1223 u20 20) u56 56),Z4708,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1935,Z5526,Z1935,Z1935⟩,⟨(R u113 Z2708 113),Z6616,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z557,Z3763,Z557,Z557⟩,⟨Z1377,(R (R Z4812 u8 8) u72 72),Z1377,Z1377⟩,⟨Z2155,Z5958,Z2155,Z2155⟩,⟨(R u113 Z2921 113),Z6889,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4032 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1497 93),(R (R Z4883 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z6115,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3048,Z7107,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3328,Z7554,(R u65 Z125 65)⟩,⟨Z1117,Z4516,Z1117,Z1117⟩,⟨(R u35 Z1782 35),(R Z5380 u20 20),(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u113 Z2553 113),Z6434,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3586,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z5635,Z1967,Z1967⟩,⟨(R u120 Z2764 120),Z6681,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3823,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1408,(R (R Z4829 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u44 (R u35 Z2198 35) 44),Z6000,(R u44 (R u35 Z2198 35) 44),(R u44 (R u35 Z2198 35) 44)⟩,⟨Z2975,Z6926,Z2975,Z2975⟩⟩,⟨⟨(R Z959 u20 20),Z4180,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1530 93),(R (R Z5080 u20 20) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),Z6156,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3065 64),Z7180,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 (R u29 Z3121 29) 45),Z7308,(R u65 Z26 65)⟩,⟨Z1020,(R Z4276 u20 20),Z1020,Z1020⟩,⟨(R u93 Z1581 93),Z5216,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6216,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3424,Z7683,(R u1 Z195 1)⟩,⟨Z1154,Z4566,Z1154,Z1154⟩,⟨(R u44 Z1832 44),(R Z5411 u20 20),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2612 113),Z6494,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z491,Z3644,Z491,Z491⟩,⟨Z1327,(R (R Z4782 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2030,Z5755,Z2030,Z2030⟩,⟨(R Z2810 u56 56),Z6758,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z3977 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1448,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1448,Z1448⟩,⟨(R u44 Z2253 44),Z6056,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2999,Z6986,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3211,Z7356,(R u1 Z43 1)⟩,⟨Z1036,Z4314,Z1036,Z1036⟩,⟨(R u80 Z1649 80),(R (R Z5319 u20 20) u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2508 113),Z6272,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3489,Z7810,(R Z270 u8 8)⟩,⟨Z1187,Z4656,Z1187,Z1187⟩,⟨(R Z1870 u108 108),(R Z5465 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2665 120),Z6550,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z534 u12 12),Z3725,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1355,(R (R Z4799 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z5852,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2879 120),Z6845,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4010 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1485 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6087,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3033,Z7056,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 Z3277 64),Z7510,(R u1 Z90 1)⟩,⟨Z1096,(R Z4392 u103 103),Z1096,Z1096⟩,⟨Z1750,(R Z5363 u20 20),Z1750,Z1750⟩,⟨(R u49 Z2525 49),Z6386,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z318,Z3545,Z318,Z318⟩,⟨Z1228,Z4728,Z1228,Z1228⟩,⟨Z1941,(R Z5543 u103 103),Z1941,Z1941⟩,⟨(R u113 Z2720 113),Z6654,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z594 76),Z3774,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1383,(R (R Z4816 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2180,Z5966,Z2180,Z2180⟩,⟨(R u113 Z2939 113),Z6904,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z923,(R (R Z4042 u8 8) u72 72),Z923,Z923⟩,⟨(R u29 Z1502 29),(R (R Z4888 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z6124,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3052,Z7122,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z141,Z3351,Z7578,Z141⟩,⟨Z1127,Z4528,Z1127,Z1127⟩,⟨(R u35 (R Z1788 u33 33) 35),(R Z5387 u20 20),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u113 Z2557 113),Z6450,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3595,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1281 93),(R (R Z4765 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z5705,Z1972,Z1972⟩,⟨(R u120 Z2772 120),Z6692,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3852,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1412,(R (R Z4833 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u35 Z2206 35),Z6012,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z2982,Z6951,Z2982,Z2982⟩⟩,⟨⟨Z968,Z4194,Z968,Z968⟩,⟨(R u93 Z1534 93),Z5100,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2384 45),Z6170,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7203,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u109 (R u93 Z3147 93) 109),Z7314,(R u65 Z30 65)⟩,⟨Z1024,(R Z4285 u20 20),Z1024,Z1024⟩,⟨(R u93 Z1591 93),Z5237,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2470 80),Z6224,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3452,Z7693,(R u65 Z221 65)⟩,⟨Z1160,Z4584,Z1160,Z1160⟩,⟨(R u44 Z1836 44),Z5422,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2628,Z6510,Z2628,Z2628⟩⟩,⟨⟨(R u76 Z499 76),Z3651,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1332,(R (R (R Z4786 u8 8) u20 20) u72 72),Z1332,Z1332⟩,⟨(R Z2051 u56 56),Z5771,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2820 120),Z6801,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R (R Z3986 u8 8) u20 20) u72 72),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1452,(R (R Z4856 u8 8) u72 72),Z1452,Z1452⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6062,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3012,Z6995,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3258 u128 128),Z7390,(R u65 Z63 65)⟩,⟨Z1040,Z4336,Z1040,Z1040⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5330 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z6284,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,Z3496,Z7846,Z290⟩,⟨Z1195,Z4676,Z1195,Z1195⟩,⟨(R u109 Z1905 109),Z5478,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2671 120),Z6560,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u76 Z542 76),Z3732,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1360,(R (R Z4803 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2133,Z5867,Z2133,Z2133⟩,⟨(R (R u120 Z2888 120) u128 128),Z6860,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6094,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,Z7084,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3317,Z7517,(R u1 Z100 1)⟩,⟨Z1106,Z4450,Z1106,Z1106⟩,⟨Z1755,(R Z5371 u20 20),Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z6410,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3564,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u120 Z1234 120),(R (R (R Z4752 u8 8) u20 20) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1948,Z5587,Z1948,Z1948⟩,⟨Z2744,Z6662,Z2744,Z2744⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z3797,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1394,(R (R Z4820 u8 8) u72 72),Z1394,Z1394⟩,⟨(R Z2185 u108 108),Z5980,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2953,Z6912,Z2953,Z2953⟩⟩,⟨⟨Z930,(R Z4126 u20 20),Z930,Z930⟩,⟨(R u29 Z1506 29),(R (R Z4893 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z6130,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3057 64),Z7150,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3357,Z7620,(R (R Z165 u12 12) u20 20)⟩,⟨Z1133,Z4536,Z1133,Z1133⟩,⟨(R u44 (R u35 Z1820 35) 44),(R (R Z5394 u20 20) u103 103),(R u44 (R u35 Z1820 35) 44),(R u44 (R u35 Z1820 35) 44)⟩,⟨(R u49 Z2577 49),Z6462,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3615,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),(R (R Z4769 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,Z5716,Z1976,Z1976⟩,⟨(R u120 Z2776 120),Z6714,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z692 u16 16),Z3866,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1420,(R (R Z4838 u8 8) u72 72),Z1420,Z1420⟩,⟨(R (R Z2236 u99 99) u108 108),Z6020,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z2986,Z6959,Z2986,Z2986⟩⟩,⟨⟨Z972,Z4214,Z972,Z972⟩,⟨Z1553,Z5138,Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z6184,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3080,Z7221,Z3080,Z3080⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37018 ok37018)
