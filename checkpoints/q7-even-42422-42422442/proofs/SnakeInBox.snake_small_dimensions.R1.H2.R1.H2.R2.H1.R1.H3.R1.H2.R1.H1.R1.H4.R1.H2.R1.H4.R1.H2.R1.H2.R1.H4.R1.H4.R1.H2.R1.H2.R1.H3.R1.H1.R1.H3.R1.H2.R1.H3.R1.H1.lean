import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s37765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905708437736) (lf 7674593209172499939340) (lf 57349)) (node (lf 90673421184014633310388236) (lf 1116999920441557020) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 110514274869385) (lf 774704903049543708) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990891) (lf 9372026963314640552008) (lf 1990891) (lf 1990891))) (node (node (lf 4899020807) (lf 3178789) (lf 8707610890496253411364) (lf 4899020807)) (node (lf 132503030849709) (lf 1135014321366990912) (lf 132503030849709) (lf 132503030849709)) (node (lf 61028197523471) (lf 1080963973643681832) (lf 61028197523471) (lf 61028197523471)) (node (lf 136904835915977) (lf 1130533258238197772) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5704491029) (lf 3424599) (lf 1044953874094161990) (lf 5704491029)) (node (lf 434217) (lf 639016) (lf 434217) (lf 434217)) (node (lf 9003002017000365523092) (lf 9150449846254446313516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 110620845065368920025317422) (lf 1130512371275055172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1351717) (lf 10940022812) (lf 1351717) (lf 1351717)) (node (lf 2089151) (lf 131954281152576) (lf 2089151) (lf 2089151)) (node (lf 6510321749) (lf 9298059832039456702516) (lf 6510321749) (lf 6510321749)) (node (lf 139104933028083) (lf 6125057697579801018376) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1335435) (lf 114852565098911132447113276) (lf 114358739402766) (lf 1335435)) (node (lf 130304812884133) (lf 123158389325864) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 9297969746852769595420) (lf 128107668906121) (lf 128107668906121)) (node (lf 6778560549) (lf 9298276018015710412876) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3326257) (lf 8781442903887011250214) (lf 13624270987)) (node (lf 12282388627) (lf 116561319460942) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 1135017065582231592) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943787) (lf 882786895388696596) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 3162467) (lf 134154378182736) (lf 1237015)) (node (lf 1564861) (lf 117659287601196) (lf 1564861) (lf 1564861)) (node (lf 135804250415303) (lf 7527082325669036064814) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129856946257) (lf 1130533262130511942) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 30239724199943) (lf 13087719478) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412128261) (lf 123158993305676) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832803997) (lf 7527136373262611120182) (lf 14832803997) (lf 14832803997)) (node (lf 9298276040563618513108) (lf 8560081958509419560968) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 10000343173) (lf 9408965512754617893054) (lf 1098997066267262996) (lf 10000343173)) (node (lf 97318524510375) (lf 954857684640227372) (lf 97318524510375) (lf 97318524510375)) (node (lf 42336231399437) (lf 8855355975473992138780) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274535) (lf 138005084799003) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 3293509) (lf 8707755012281399296048) (lf 112711552835723)) (node (lf 1098981675319574676) (lf 1144037459110920259) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7718232147) (lf 1080980466318344232) (lf 7718232147) (lf 7718232147)) (node (lf 132507057873101) (lf 1130534358420930582) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 237595) (lf 3285391) (lf 135255768875116) (lf 237595)) (node (lf 4094074909) (lf 136351119769646) (lf 4094074909) (lf 4094074909)) (node (lf 136903762043093) (lf 918829986730311726) (lf 136903762043093) (lf 136903762043093)) (node (lf 132507192074449) (lf 138005219836022) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 22542605918217) (lf 15033172035) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 138552693194836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2089183) (lf 8855337980866691924032) (lf 2089183) (lf 2089183)) (node (lf 140204444672243) (lf 8707800026287440527368) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 4764852231) (lf 3227913) (lf 972891878788300822) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 963877534721294388) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 918828887084204072) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 1130531058946473992) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593105863866925062) (lf 3457359) (lf 108864805060676) (lf 9961593105863866925062)) (node (lf 1107986125593821334) (lf 112160655638556) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704738771155) (lf 9150368781461153497132) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298240007368016167084) (lf 1130533259983028262) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1564815) (lf 3219847) (lf 1564815) (lf 1564815)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)) (node (lf 778323) (lf 7527091336166825705524) (lf 778323) (lf 778323)) (node (lf 16577896691) (lf 16846323828) (lf 16577896691) (lf 16577896691))) (node (node (lf 57727649128457) (lf 878301993364799516) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 139654889193596) (lf 1646665) (lf 1646665)) (node (lf 827459) (lf 9150539929242110165056) (lf 827459) (lf 827459)) (node (lf 9372063017957968363734) (lf 6051171644292049518604) (lf 9372063017957968363734) (lf 9372063017957968363734))))) (node (node (node (node (lf 548871) (lf 136905574121688) (lf 107761535320076) (lf 548871)) (node (lf 97318390292621) (lf 94560953106467) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906183) (lf 6715398554930970476572) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990819) (lf 1135019264605536332) (lf 1990819) (lf 1990819))) (node (node (lf 9195012228) (lf 3326245) (lf 8707655926492527198244) (lf 9195012228)) (node (lf 131953275027628) (lf 1080973869248479267) (lf 131953275027628) (lf 131953275027628)) (node (lf 100949364644900102929432590) (lf 918839882200645672) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803273) (lf 16845471756) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117108525670547) (lf 3391835) (lf 127556637229126) (lf 117108525670547)) (node (lf 8120705065) (lf 16107044904) (lf 8120705065) (lf 8120705065)) (node (lf 65426780905495) (lf 7896125292435443646508) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192058031) (lf 1130531062973005892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88255274414894044026257412) (lf 1597480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559217) (lf 112163608428616) (lf 12953559217) (lf 12953559217)) (node (lf 6241820749) (lf 7896125296833490157620) (lf 6241820749) (lf 6241820749)) (node (lf 139104664576181) (lf 8707601867903835865096) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7158066364012550996100) (lf 1139548161054572732) (lf 130851414065166) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 136352529055784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262138234951729288) (lf 9297978754052024352796) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 1144030862041055310) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888523) (lf 3506491) (lf 8560226090190170095654) (lf 24740957888523)) (node (lf 1482805) (lf 138546787237955) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078755400) (lf 963882476215304232) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68727060930667) (lf 1130534358286712852) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14429642899) (lf 3309923) (lf 1108013066178445416) (lf 14429642899)) (node (lf 1564851) (lf 138550008840236) (lf 1564851) (lf 1564851)) (node (lf 118211661586583) (lf 819750794927980590) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856716849) (lf 13288562758) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88859811120685952352403462) (lf 13422362691) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 139651667968076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826911) (lf 918834384776822838) (lf 1826911) (lf 1826911)) (node (lf 9298262528114529304756) (lf 7305793433487435923464) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 127553281785876) (lf 11074117765)) (node (lf 97318524477583) (lf 1080971124496269356) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 954848888547295260) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798631) (lf 1130484879457419272) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552966797) (lf 3227975) (lf 8781587024572645507120) (lf 112711552966797)) (node (lf 1499191) (lf 1144046259834699888) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 1008923970718318632) (lf 14295916691) (lf 14295916691)) (node (lf 130307900154029) (lf 1130500274499485732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10478164980977407000588) (lf 3482023) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 105565196386356) (lf 8389107741) (lf 8389107741)) (node (lf 123709622493385) (lf 9298077843139431333934) (lf 123709622493385) (lf 123709622493385)) (node (lf 132507057856689) (lf 1130533264412213352) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 57727649128487) (lf 16644333688) (lf 57727649128487) (lf 57727649128487)) (node (lf 47834057990151) (lf 136353804124246) (lf 47834057990151) (lf 47834057990151)) (node (lf 193520556818524) (lf 918839882334961728) (lf 193520556818524) (lf 193520556818524)) (node (lf 140204444672215) (lf 1071975467697684488) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 9597689991) (lf 3195149) (lf 1044953870872936470) (lf 9597689991)) (node (lf 35737416622125) (lf 1144021519816441908) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 1144008871808172072) (lf 130305886822541) (lf 130305886822541)) (node (lf 57731139051561) (lf 1130538755527983112) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3422724115) (lf 3293521) (lf 114362363281476) (lf 3422724115)) (node (lf 3691421737) (lf 123155772080156) (lf 3691421737) (lf 3691421737)) (node (lf 134705007239381) (lf 810742496161595436) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298240007367613317292) (lf 16845684774) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1843357) (lf 3441021) (lf 1843357) (lf 1843357)) (node (lf 4228309039) (lf 117659958689846) (lf 4228309039) (lf 4228309039)) (node (lf 1827037) (lf 9371765743541136310324) (lf 1827037) (lf 1827037)) (node (lf 16577880243) (lf 8707493781512778776584) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745468587) (lf 918820090991370268) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 900805692213231644) (lf 57729796874311) (lf 57729796874311)) (node (lf 876611) (lf 9371909865326282195008) (lf 876611) (lf 876611)) (node (lf 9372063017957162926262) (lf 972858892767887372) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 1204357) (lf 2072827) (lf 1062968268711362572) (lf 1204357)) (node (lf 130303739125901) (lf 105564055535656) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 7822203199355556839452) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 9298113888429124780108) (lf 7315726437) (lf 7315726437))) (node (node (lf 13422895238) (lf 3309863) (lf 14496858148) (lf 13422895238)) (node (lf 1466419) (lf 112163272900684) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 1116998268757737512) (lf 53331750412365) (lf 53331750412365)) (node (lf 1117020816129425608) (lf 1130517865209397262) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117110136348821) (lf 3318163) (lf 1044953874765250640) (lf 117110136348821)) (node (lf 499755) (lf 95669054717996) (lf 499755) (lf 499755)) (node (lf 12618104419007622332438) (lf 9371864818334892130348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1144046262788374758) (lf 1130538759554515012) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 125906229436549) (lf 11678277678) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 123158724870216) (lf 614467) (lf 614467)) (node (lf 6241755165) (lf 9371864822732938641460) (lf 6241755165) (lf 6241755165)) (node (lf 139104933028021) (lf 972868788104249352) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 2483101701) (lf 14093884496544902529118) (lf 96766955749396) (lf 2483101701)) (node (lf 1433647) (lf 810742501865848876) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 7822284264148849655836) (lf 5302231115) (lf 5302231115)) (node (lf 16443547845) (lf 9372026969911710318676) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3408193) (lf 1062968270456193062) (lf 42334217805837)) (node (lf 64324987297813) (lf 1080980466318344259) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353737) (lf 1135019264605519912) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727060930605) (lf 16845537300) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429905047) (lf 3228009) (lf 15839461484) (lf 14429905047)) (node (lf 2056371) (lf 105564793733166) (lf 2056371) (lf 2056371)) (node (lf 9076798002144061571270) (lf 9371765740242601426990) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129454063665) (lf 1130533262801600592) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 127005875298439) (lf 639011) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 16107044942) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376054863) (lf 9150503894947532996662) (lf 6376054863) (lf 6376054863)) (node (lf 69827109511255) (lf 8707745983091911983112) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 91269531746326) (lf 13221798021)) (node (lf 96218744414351) (lf 1135014320024813612) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 9298113862040845713436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257863) (lf 1130500272620437512) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828892453707914) (lf 3457353) (lf 14496956464) (lf 918828892453707914)) (node (lf 65424633159703) (lf 1144052856904466556) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 1135039055815114792) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104396091597) (lf 1130533259848810532) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10537312397) (lf 3277173) (lf 10537312397) (lf 10537312397)) (node (lf 16980123837) (lf 116560312827956) (lf 16980123837) (lf 16980123837)) (node (lf 1008925627905638600) (lf 1116988373153202222) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1085498367919587504) (lf 16846225512) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288670245) (lf 16912449603) (lf 3288670245) (lf 3288670245)) (node (lf 127008023060679) (lf 136354475212896) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025179345) (lf 9150503900445091135552) (lf 123710025179345) (lf 123710025179345)) (node (lf 136905775308983) (lf 8781695088973470040072) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 10134610055) (lf 3244303) (lf 127553416003606) (lf 10134610055)) (node (lf 62126769446959) (lf 1116999922186387510) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132620) (lf 954858784151683112) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807751488355205487820872) (lf 1130485979237498892) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14161191059) (lf 3293523) (lf 1108004268743245892) (lf 14161191059)) (node (lf 532535) (lf 139648446742556) (lf 532535) (lf 532535)) (node (lf 134704738771093) (lf 819749695416352812) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856700463) (lf 138003206242352) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 303139) (lf 3359103) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 138550679928886) (lf 12953575599) (lf 12953575599)) (node (lf 1827027) (lf 8265006135112823734324) (lf 1827027) (lf 1827027)) (node (lf 68727329415253) (lf 7231790284410349322248) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15772016811) (lf 954848888547205148) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 1080949679992406044) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925349) (lf 9372062987713613070400) (lf 1925349) (lf 1925349)) (node (lf 8121147509) (lf 6125057699778824273932) (lf 8121147509) (lf 8121147509))))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 82472901722126) (lf 1204359)) (node (lf 103915728511117) (lf 112155286634531) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 7084360458003596869660) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 9298122895628379537484) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3457327) (lf 134151425392676) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 1080976073842098252) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192783) (lf 963880277192015912) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040960235) (lf 1130537656418992142) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519248530) (lf 3473761) (lf 8707908152260916215888) (lf 954862087519248530)) (node (lf 516139) (lf 109962706092076) (lf 516139) (lf 516139)) (node (lf 135804250415315) (lf 1144008871808450604) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144046262788341934) (lf 1130517868967493702) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1026919682161262724) (lf 12080144436) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 139651399532616) (lf 1663171) (lf 1663171)) (node (lf 16980386013) (lf 9298113875234985246772) (lf 16980386013) (lf 16980386013)) (node (lf 139104664461525) (lf 91268592222216) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483200005) (lf 1148555360443678942) (lf 8707800032884510294036) (lf 2483200005)) (node (lf 25841409253391) (lf 918828887084204067) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772246155) (lf 7822320292945868685340) (lf 15772246155) (lf 15772246155)) (node (lf 1892455) (lf 137998641618964) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121271134789642) (lf 3547567) (lf 130853024677926) (lf 9887797121271134789642)) (node (lf 103915996881045) (lf 1080981571400237142) (lf 103915996881045) (lf 103915996881045)) (node (lf 131956429430984) (lf 131948912164904) (lf 131956429430984) (lf 131956429430984)) (node (lf 68726792233005) (lf 1130511268676403222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 188437) (lf 3195245) (lf 129757942218856) (lf 188437)) (node (lf 4362575917) (lf 116559910174766) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061472918) (lf 9371810776238875213870) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13577312604388730732592) (lf 138004280311912) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1035927981061849222) (lf 14228676692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 117661971955796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114603743) (lf 1116992771199713334) (lf 17114603743) (lf 17114603743)) (node (lf 69826975260727) (lf 8560181037701221892104) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 8560172038198548529174) (lf 2617319431)) (node (lf 7010555477762724118670) (lf 900827139937992756) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 810742494416699432) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911015) (lf 1130512367248523272) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863536651) (lf 3457357) (lf 130853695766576) (lf 43433863536651)) (node (lf 135801968320663) (lf 98966515908636) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262509879364) (lf 6715398563727063498796) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104127590573) (lf 1130512369261789222) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 990895282651824268) (lf 3252619) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12684992669) (lf 136351522422836) (lf 12684992669) (lf 12684992669)) (node (lf 1117015867454554312) (lf 9371900848231422787630) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1085497268139327664) (lf 1130537662861443182) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7046766629) (lf 85764591607836) (lf 7046766629) (lf 7046766629)) (node (lf 963880284776317062) (lf 138554572243056) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101305041) (lf 1080969471202017344) (lf 15101305041) (lf 15101305041)) (node (lf 140204310323415) (lf 129751499767816) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13355901063) (lf 3440925) (lf 135249997512726) (lf 13355901063)) (node (lf 62126769446953) (lf 954868679756505152) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523106831) (lf 1080962874132037672) (lf 44535523106831) (lf 44535523106831)) (node (lf 108807751488355205487591464) (lf 1130512367516958732) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1220629) (lf 3424597) (lf 972891882009526342) (lf 1220629)) (node (lf 991287) (lf 12214255656) (lf 991287) (lf 991287)) (node (lf 9003002018649834406084) (lf 7379562415175108132908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438291503) (lf 1130537658700693552) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1351843) (lf 3473791) (lf 1351843) (lf 1351843)) (node (lf 1564855) (lf 12885540928) (lf 1564855) (lf 1564855)) (node (lf 2056403) (lf 7527172400960118521908) (lf 2056403) (lf 2056403)) (node (lf 66528305913909) (lf 7674521149379438624776) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 59926672416805) (lf 1008892084880957468) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101532530700077006856) (lf 6420241642551826022428) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1925351) (lf 1080973869248528456) (lf 1925351) (lf 1925351)) (node (lf 136905775554777) (lf 8781388846397831544844) (lf 136905775554777) (lf 136905775554777)))))) (node (node (node (node (node (lf 90117) (lf 136905708437720) (lf 8781397853597086302220) (lf 90117)) (node (lf 90673421238059478307651596) (lf 1134992876326379548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311039013063) (lf 9150359765465805717532) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925315) (lf 963882476215320652) (lf 1925315) (lf 1925315))) (node (node (lf 4899020805) (lf 3195173) (lf 91270471270436) (lf 4899020805)) (node (lf 132504104607919) (lf 1144019866924638272) (lf 132504104607919) (lf 132504104607919)) (node (lf 100949364644900102929465414) (lf 1116992771199516712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803301) (lf 1130534357749841932) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5704687637) (lf 3490135) (lf 1071975471858434118) (lf 5704687637)) (node (lf 8120606761) (lf 14227767336) (lf 8120606761) (lf 8120606761)) (node (lf 9003002018649834291348) (lf 9298023798844391161900) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203907735787) (lf 1130517868833275972) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29140078370853) (lf 10469531676) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 9371846808334429126708) (lf 6510321741) (lf 6510321741)) (node (lf 136905641320661) (lf 6493992579054663139336) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1597579) (lf 139104664527037) (lf 1044953870336065550) (lf 1597579)) (node (lf 130303739076749) (lf 131948911853603) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 7527091322972686172188) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 9372062994310682837068) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624500363) (lf 3277107) (lf 96768163708966) (lf 13624500363)) (node (lf 16308953267) (lf 117660831105102) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632502292552) (lf 1144024264971190312) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15772246187) (lf 1130511268542185492) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691175955) (lf 3195235) (lf 135253889826896) (lf 3691175955)) (node (lf 1548467) (lf 123156845821996) (lf 1548467) (lf 1548467)) (node (lf 119311441649815) (lf 9297969756748374245422) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856946225) (lf 1130534361642156102) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 56628540203047) (lf 12886237248) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943860034904130) (lf 131955086458956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16980353229) (lf 9150449851752004452406) (lf 16980353229) (lf 16980353229)) (node (lf 9298276040563618513076) (lf 8707655911099364409352) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 11074084997) (lf 3162371) (lf 1108004265522020372) (lf 11074084997)) (node (lf 97318524510351) (lf 954870334929666092) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 9150503880653881835548) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927751) (lf 2056219) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049477) (lf 3342661) (lf 108863462883376) (lf 95118293049477)) (node (lf 1098977826827436180) (lf 1117024657037197347) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102158438002440724053245970) (lf 1117009263874179112) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057873069) (lf 1130537656955863062) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 221203) (lf 3375473) (lf 134156391448686) (lf 221203)) (node (lf 8389107765) (lf 138550143057966) (lf 8389107765) (lf 8389107765)) (node (lf 123709622509769) (lf 7822338317239982850094) (lf 123709622509769) (lf 123709622509769)) (node (lf 132507192074417) (lf 1769499) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 57727112241189) (lf 15033983072) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 139652204838996) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 9150485886046581620800) (lf 1843297) (lf 1843297)) (node (lf 136905775538391) (lf 114358336749576) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 2617434119) (lf 3293449) (lf 8560226081394077073430) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 1116991674574110772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 954857684640038952) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908841) (lf 1130533257969762312) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 3178833) (lf 972891881875308612) (lf 11745222795)) (node (lf 1107989974220062870) (lf 10469621788) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311307530389) (lf 9371729710346070769708) (lf 119311307530389) (lf 119311307530389)) (node (lf 8855504637150434525356) (lf 1130534359494672422) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1826959) (lf 3375485) (lf 1826959) (lf 1826959)) (node (lf 4362592311) (lf 112162400469046) (lf 4362592311) (lf 4362592311)) (node (lf 778315) (lf 819754093462863924) (lf 778315) (lf 778315)) (node (lf 16443662547) (lf 16846340214) (lf 16443662547) (lf 16443662547))) (node (node (lf 7046766601) (lf 864776894858919964) (lf 7046766601) (lf 7046766601)) (node (lf 44535120453701) (lf 774704900767809564) (lf 44535120453701) (lf 44535120453701)) (node (lf 876647) (lf 9298113881832055013440) (lf 876647) (lf 876647)) (node (lf 9372063017957968363702) (lf 6124958620587021942796) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056315) (lf 972891878117212172) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 94568939094056) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502125705) (lf 7084333436405832597532) (lf 119310502125705) (lf 119310502125705)) (node (lf 1597603) (lf 1144026463994495052) (lf 1597603) (lf 1597603))) (node (node (lf 109960357789828) (lf 3162407) (lf 96768029491236) (lf 109960357789828)) (node (lf 1080969475564880044) (lf 1080973874818842696) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100949364644899552838074382) (lf 105558351282216) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052579048063176) (lf 1130485979371716622) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117110136283283) (lf 3440987) (lf 129755660517446) (lf 117110136283283)) (node (lf 991297) (lf 16643981352) (lf 991297) (lf 991297)) (node (lf 12618104422856248672326) (lf 8855355984270085161004) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140203907735727) (lf 1130533261996294212) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99517413499013) (lf 11544059948) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304816) (lf 13422411848) (lf 106115624304816) (lf 106115624304816)) (node (lf 8389369941) (lf 8855355988668131672116) (lf 8389369941) (lf 8389369941)) (node (lf 134706483601589) (lf 8781388844198808289288) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1089541) (lf 1139548160517701820) (lf 82473304375316) (lf 1089541)) (node (lf 8707709976289488486540) (lf 138551552344104) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262142083443769480) (lf 7379562406379015110684) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 1117024657037197390) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 3522875) (lf 8707800042780114944038) (lf 42333143932939)) (node (lf 3557072917) (lf 138551552344142) (lf 3557072917) (lf 3557072917)) (node (lf 123709085556937) (lf 1008918473160097832) (lf 123709085556937) (lf 123709085556937)) (node (lf 68726792478797) (lf 1130538756333289492) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118209782145171) (lf 3342691) (lf 15571026024) (lf 118209782145171)) (node (lf 1564843) (lf 139649520484396) (lf 1564843) (lf 1564843)) (node (lf 135804116164759) (lf 7822239238048180518958) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129722695761) (lf 16845946950) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100617059360903) (lf 13423370312) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 14227767374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510338135) (lf 7822338321638029361206) (lf 6510338135) (lf 6510338135)) (node (lf 9298276040562678857908) (lf 7674728314962298044424) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 13221601413) (lf 3260675) (lf 129752305074196) (lf 13221601413)) (node (lf 131403519221927) (lf 1116987276527599660) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 1116978477548552220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 6912794663) (lf 1130485978969063432) (lf 6912794663) (lf 6912794663))) (node (node (lf 774704907278172292) (lf 3293511) (lf 114361021104176) (lf 774704907278172292)) (node (lf 3691307031) (lf 1135043453861691459) (lf 3691307031) (lf 3691307031)) (node (lf 16309215443) (lf 1117015860944044072) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091621) (lf 1130511269615927332) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10478164998020038606868) (lf 3178869) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 109963242962996) (lf 12953559221) (lf 12953559221)) (node (lf 136904298930389) (lf 9371864819434403758126) (lf 136904298930389) (lf 136904298930389)) (node (lf 132507057660081) (lf 1130534363923857512) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2751782921) (lf 16643981379) (lf 2751782921) (lf 2751782921)) (node (lf 98531217785703672605851654) (lf 138552827412566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348688) (lf 7822338327135587500096) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204444672183) (lf 1108004264716713992) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 10134560903) (lf 3244301) (lf 1062968269382451222) (lf 10134560903)) (node (lf 62125695688749) (lf 864791188510081078) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132676) (lf 819750793317302312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642313) (lf 16845438984) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5570207763) (lf 3342673) (lf 1044953873959944260) (lf 5570207763)) (node (lf 450613) (lf 131951865233436) (lf 450613) (lf 450613)) (node (lf 121510599237781) (lf 9371756731943835041836) (lf 121510599237781) (lf 121510599237781)) (node (lf 1957999) (lf 1130511270421233712) (lf 1957999) (lf 1957999))) (node (node (lf 1843393) (lf 3473789) (lf 1843393) (lf 1843393)) (node (lf 8523341879) (lf 123157516910646) (lf 8523341879) (lf 8523341879)) (node (lf 1810643) (lf 7379562419573154644020) (lf 1810643) (lf 1810643)) (node (lf 9224480056519836713138) (lf 972855593964519432) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11611234443) (lf 918841536836894748) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 918820090991149084) (lf 44535120453641) (lf 44535120453641)) (node (lf 942147) (lf 9150666030031676768320) (lf 942147) (lf 942147)) (node (lf 9372058511608756486326) (lf 8559955859918876213260) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1335429) (lf 2089211) (lf 14496661516) (lf 1335429)) (node (lf 103915728511141) (lf 109955994943523) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 9150368772665060474908) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 9371900864724097204300) (lf 7852597349) (lf 7852597349))) (node (node (lf 13422895236) (lf 3326247) (lf 8707908128071660404772) (lf 13422895236)) (node (lf 3691421747) (lf 954875276826345539) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 918844280247222312) (lf 62127843434573) (lf 62127843434573)) (node (lf 1117024664621465800) (lf 138003205963790) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 117110136283269) (lf 3375457) (lf 1062968273274765392) (lf 117110136283269)) (node (lf 499739) (lf 98967589650476) (lf 499739) (lf 499739)) (node (lf 12618104422856248573974) (lf 954857684640317484) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9372026984762366017710) (lf 13153894427) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 810742502000967812) (lf 13087653934) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 680003) (lf 131954818023496) (lf 680003) (lf 680003)) (node (lf 8389369885) (lf 1116991671688085556) (lf 8389369885) (lf 8389369885)) (node (lf 136905641205973) (lf 8560036922513145774088) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4630585349) (lf 14093884496544902398014) (lf 972885281584218132) (lf 4630585349)) (node (lf 26941189316623) (lf 864785690750451747) (lf 26941189316623) (lf 26941189316623)) (node (lf 99740291179273090748661770) (lf 9150449837458353291292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547813) (lf 9372081013107238862932) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652997285959254020) (lf 3473729) (lf 14496874534) (lf 9887652997285959254020)) (node (lf 99517816152213) (lf 1117009268907638868) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734856) (lf 1144026463994478632) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722466349) (lf 1130494776001740822) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145159) (lf 3309929) (lf 15973679214) (lf 118209782145159)) (node (lf 2056363) (lf 109962840309806) (lf 2056363) (lf 2056363)) (node (lf 8191327264458147414166) (lf 7527136368864564609070) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13577312605488510992464) (lf 1130534362313244752) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 819750800901554310) (lf 639043) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907571875973) (lf 16643981390) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523604055) (lf 9298077847537477845046) (lf 8523604055) (lf 8523604055)) (node (lf 69827109511223) (lf 107761266884616) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 972874286601994262) (lf 7231862348606289805445)) (node (lf 131403384971407) (lf 864786790262095907) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 9298275991627431346204) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257831) (lf 882780298318929928) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 3244363) (lf 8781695110963702595632) (lf 7527046286980775231620)) (node (lf 100617327796375) (lf 10469310492) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 1144046255204073512) (lf 1744981) (lf 1744981)) (node (lf 139104396091565) (lf 16845668388) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14832345237) (lf 3309941) (lf 14832345237) (lf 14832345237)) (node (lf 12685058221) (lf 117659824472116) (lf 12685058221) (lf 12685058221)) (node (lf 1117015867454570708) (lf 1135002771931119662) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8892402629997261095088) (lf 1130534364192292972) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 26940786647049) (lf 16913031292) (lf 26940786647049) (lf 26940786647049)) (node (lf 118210990497927) (lf 138553498501216) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101321433) (lf 9298077853035035983936) (lf 15101321433) (lf 15101321433)) (node (lf 140204310421719) (lf 127552476479496) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11208351879) (lf 3424537) (lf 129752439291926) (lf 11208351879)) (node (lf 35737416605737) (lf 1135007169977540662) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854107422429315212) (lf 864790088797028392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807751488355205487820840) (lf 1130494775330652172) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013723795) (lf 3342675) (lf 14497120324) (lf 12013723795)) (node (lf 8120705079) (lf 11543085096) (lf 8120705079) (lf 8120705079)) (node (lf 134705007206597) (lf 9150404810258172526636) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826438324303) (lf 1130531061630828592) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 319523) (lf 3383707) (lf 319523) (lf 319523)) (node (lf 1581247) (lf 139650191573046) (lf 1581247) (lf 1581247)) (node (lf 1827019) (lf 8855301945472603127860) (lf 1827019) (lf 1827019)) (node (lf 68727597867109) (lf 8559955857719852957704) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8633859947400709554314) (lf 954870333855924252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 1116978477548240924) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 9372081002112122585152) (lf 1990885) (lf 1990885)) (node (lf 8121147497) (lf 6493992581253686394892) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 1335431) (lf 14020088513050675347548) (lf 91268994875406) (lf 1335431)) (node (lf 130304812916909) (lf 112163272884264) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668971721) (lf 7379508363183486566428) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 9371909871923351961676) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3178801) (lf 7305703377987562766374) (lf 11476770955)) (node (lf 12282405043) (lf 1117004870861127756) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1008916274136809512) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726091) (lf 16845488142) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087049461892) (lf 3490145) (lf 127557308317776) (lf 954862087049461892)) (node (lf 516123) (lf 112161729380396) (lf 516123) (lf 516123)) (node (lf 119311441748119) (lf 9371900847131911159852) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144045712696983726) (lf 118760543928347) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8412526040113556504708) (lf 13087703092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 13690847308) (lf 1728707) (lf 1728707)) (node (lf 15101304989) (lf 9150593965840568942644) (lf 15101304989) (lf 15101304989)) (node (lf 139104664461493) (lf 7305703361494888349704) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630683653) (lf 1148555360443678910) (lf 114359142055956) (lf 4630683653)) (node (lf 61026049777679) (lf 918841537910636588) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 918820091125661724) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449944167) (lf 137998775836694) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136196747268) (lf 3178821) (lf 972885283463266352) (lf 81000834017453136196747268)) (node (lf 134702322458773) (lf 1117010368419266646) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080987069898653896) (lf 136347495546920) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 110016824881924623630630988) (lf 138003206029334) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 188425) (lf 3244397) (lf 134155988795496) (lf 188425)) (node (lf 4362575901) (lf 117659421818926) (lf 4362575901) (lf 4362575901)) (node (lf 9076798001593970114710) (lf 900815588220796974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192107241) (lf 138004548747372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8486322024707295297670) (lf 14362001443) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 123159530176596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843423) (lf 7527172407557188288576) (lf 1843423) (lf 1843423)) (node (lf 69826975162455) (lf 108860778528776) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 107762206408726) (lf 4764803079)) (node (lf 8781505959783715651750) (lf 918833285130780707) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871693) (lf 819749693805658152) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781959) (lf 1130517864806744072) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863536647) (lf 3490125) (lf 7674737355146901635140) (lf 43433863536647)) (node (lf 855784546461073558) (lf 100066027552796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12544200348022960848916) (lf 7084333445201925619756) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 130307497500845) (lf 1130517866820010022) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237135) (lf 3342711) (lf 1237135) (lf 1237135)) (node (lf 16980091053) (lf 138550545711156) (lf 16980091053) (lf 16980091053)) (node (lf 778333) (lf 9298276001523035996206) (lf 778333) (lf 778333)) (node (lf 7986913395) (lf 1130538762373087342) (lf 7986913395) (lf 7986913395))) (node (node (lf 57727112224777) (lf 774708756574732316) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035937878814244998) (lf 139654083887216) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101272273) (lf 1116998268757852224) (lf 15101272273) (lf 15101272273)) (node (lf 140204310323383) (lf 130851011411976) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13356032135) (lf 3473693) (lf 6494001601647080685604) (lf 13356032135)) (node (lf 11216124826914795126824) (lf 1080971125838446656) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 61028331806735) (lf 1116991671687872552) (lf 61028331806735) (lf 61028331806735)) (node (lf 108807751488355205353373736) (lf 1130517865075179532) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1946329107) (lf 3539285) (lf 8560226107782356140102) (lf 1946329107)) (node (lf 4362510377) (lf 12885426216) (lf 4362510377) (lf 4362510377)) (node (lf 8117540287063797563540) (lf 7527136367765052981292) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 61029808201775) (lf 1130538758212337712) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1368227) (lf 3506559) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 116561118134336) (lf 17114325175) (lf 17114325175)) (node (lf 2056395) (lf 7822320306140008218676) (lf 2056395) (lf 2056395)) (node (lf 68727329169461) (lf 8559964864919107715080) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 59926672416781) (lf 1080949679992627228) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614661) (lf 6641602571436743295004) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990887) (lf 1144024264971239496) (lf 1990887) (lf 1990887)) (node (lf 136905775456473) (lf 90169349013516) (lf 136905775456473) (lf 136905775456473)))))) (node (node (node (node (node (lf 286725) (lf 1121531563521933528) (lf 7305703363693911605260) (lf 286725)) (node (lf 90673421238059478307602444) (lf 1135014318951071772) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035271) (lf 9371720694350722990108) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925283) (lf 1080976068271784012) (lf 1925283) (lf 1925283))) (node (node (lf 4899282953) (lf 3227941) (lf 7305703376888051138596) (lf 4899282953)) (node (lf 132504104607917) (lf 918844288233209928) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364581849158054887438) (lf 1144014369366392872) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132506789388489) (lf 1130537656284774412) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46732801187861) (lf 3539287) (lf 1108004268877463622) (lf 46732801187861)) (node (lf 991285) (lf 14362001448) (lf 991285) (lf 991285)) (node (lf 1761367) (lf 9371810775139363586092) (lf 1761367) (lf 1761367)) (node (lf 132507192090799) (lf 118760409694235) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88255274378863047984037892) (lf 13087506460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 138551351017536) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389402717) (lf 918833285265195060) (lf 8389402717) (lf 8389402717)) (node (lf 136905641320629) (lf 972867688592605192) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1335443) (lf 1139548161054703836) (lf 1062968268845580302) (lf 1335443)) (node (lf 6936768500368374268044) (lf 131954482479144) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7969930299079227113608) (lf 819740899323330588) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 9372081008709192351820) (lf 16443580645) (lf 16443580645))) (node (node (lf 909820592747806859) (lf 3359035) (lf 972885282792177702) (lf 909820592747806859)) (node (lf 16308920467) (lf 131954482479182) (lf 16308920467) (lf 16308920467)) (node (lf 12396716465226540220488) (lf 112155421147176) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9224444023324234301610) (lf 138003206012948) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5838921751) (lf 3228003) (lf 1062977069904658536) (lf 5838921751)) (node (lf 1548459) (lf 131952938975276) (lf 1548459) (lf 1548459)) (node (lf 135804250415255) (lf 7084369475098456277038) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856913489) (lf 1130537660177088582) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88859811084653856798556166) (lf 12885450816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 136353133035596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832738461) (lf 9371810780636921724982) (lf 14832738461) (lf 14832738461)) (node (lf 9298276040563618382004) (lf 8781442887394336833544) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 14496727060) (lf 13221568645)) (node (lf 131403519221931) (lf 1008900885470511148) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388872717) (lf 9298077833243826683932) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927719) (lf 1130480481410842632) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 3162439) (lf 972891880533131312) (lf 112710479093893)) (node (lf 9002857884217955877012) (lf 1117024662070427760) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 1135023662652096552) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639757) (lf 1130538756467507222) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 221195) (lf 3408241) (lf 135256305746036) (lf 221195)) (node (lf 4094009373) (lf 139649654702126) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930391) (lf 8855355985369596788782) (lf 136904298930391) (lf 136904298930391)) (node (lf 132507191877809) (lf 1769595) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288670247) (lf 16107044931) (lf 3288670247) (lf 3288670247)) (node (lf 47834058006599) (lf 123159664394326) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401457348688) (lf 9298059838636526469184) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775538359) (lf 1044953869933412360) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 4764917767) (lf 3326217) (lf 8707800033984021921814) (lf 4764917767)) (node (lf 1450033) (lf 1116999922052169780) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 1116987273641295912) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129454227529) (lf 1130534357481406472) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11745222791) (lf 3211601) (lf 8560226106682844512324) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 116558702215196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319301) (lf 7379508371979579588652) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298240007368015970476) (lf 1130537658029604902) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 122058542596238) (lf 3391869) (lf 122058542596238) (lf 122058542596238)) (node (lf 4362592303) (lf 12214452278) (lf 4362592303) (lf 4362592303)) (node (lf 680011) (lf 7822239241346715402292) (lf 680011) (lf 680011)) (node (lf 16443662515) (lf 5460866824533992112136) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400875) (lf 878307490923020316) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 783712100156768284) (lf 57729259987013) (lf 57729259987013)) (node (lf 843843) (lf 9371900858127027437632) (lf 843843) (lf 843843)) (node (lf 9372063017957968232630) (lf 6051198665889813790732) (lf 9372063017957968232630) (lf 9372063017957968232630))))) (node (node (node (node (lf 1106053) (lf 1024123) (lf 8560226075896518934540) (lf 1106053)) (node (lf 95119232770189) (lf 107213926793256) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 7527055294175667142684) (lf 128106595147913) (lf 128106595147913)) (node (lf 8929278100447367282850) (lf 7896161338824648720460) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 109960357789828) (lf 3211559) (lf 114360215797796) (lf 109960357789828)) (node (lf 131954281685166) (lf 1135017070347386952) (lf 131954281685166) (lf 131954281685166)) (node (lf 1712209) (lf 1008911876090232872) (lf 1712209) (lf 1712209)) (node (lf 1117024664621465828) (lf 1130494775464869902) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 99516339626117) (lf 3473755) (lf 130855172161606) (lf 99516339626117)) (node (lf 991273) (lf 16912449576) (lf 991273) (lf 991273)) (node (lf 12617996332616565440534) (lf 9150503889449974857772) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140203773485231) (lf 1130534361507938372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 125906229502117) (lf 11543273516) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 116561655005256) (lf 565315) (lf 565315)) (node (lf 6241820701) (lf 9150503893848021368884) (lf 6241820701) (lf 6241820701)) (node (lf 139104933028069) (lf 90169080578056) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 872488965) (lf 9335178535360133824700) (lf 8707601874500905631764) (lf 872488965)) (node (lf 8707709974640019669132) (lf 139646432993320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443753096) (lf 7527136358968959959068) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 1144052852273938510) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957888517) (lf 3350935) (lf 114360350015526) (lf 24740957888517)) (node (lf 7852171301) (lf 139651063988302) (lf 7852171301) (lf 7852171301)) (node (lf 132505178579145) (lf 1080976068271767592) (lf 132505178579145) (lf 132505178579145)) (node (lf 68726792478765) (lf 9932333076) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12282159239) (lf 3178857) (lf 1071986468182671468) (lf 12282159239)) (node (lf 2056383) (lf 98967723868206) (lf 2056383) (lf 2056383)) (node (lf 135804653068487) (lf 7896026214343152943150) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129722695729) (lf 138003206504528) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 127005875364007) (lf 13690830915) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 14362001486) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338127) (lf 7896125297933001785398) (lf 6510338127) (lf 6510338127)) (node (lf 2023543) (lf 972885280778911752) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 134150351650836) (lf 11074183301)) (node (lf 131404458762415) (lf 1116999921515298860) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827885064449117683724) (lf 1144000075715428380) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040927463) (lf 1130493675550572552) (lf 16040927463) (lf 16040927463))) (node (node (lf 918820095354028164) (lf 3342663) (lf 1044953872617766960) (lf 918820095354028164)) (node (lf 7986405415) (lf 1135043458626453624) (lf 7986405415) (lf 7986405415)) (node (lf 14430134419) (lf 1144037459110920232) (lf 14430134419) (lf 14430134419)) (node (lf 132507057823949) (lf 1130512369127571492) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10478164998020038606860) (lf 3195253) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 112162266251316) (lf 12953559213) (lf 12953559213)) (node (lf 136903762026697) (lf 954858784151945262) (lf 136903762026697) (lf 136903762026697)) (node (lf 132506789224625) (lf 1130537662458789992) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7046766631) (lf 16644595832) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 139652339056726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 193520556818512) (lf 7896125303430559924288) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775440087) (lf 14496628744) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 11208302727) (lf 3162383) (lf 14496743446) (lf 11208302727)) (node (lf 35737416622121) (lf 954863182198366262) (lf 35737416622121) (lf 35737416622121)) (node (lf 8117504253868195217548) (lf 900815587817930792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642281) (lf 1130481581190922252) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3162451) (lf 1062968272469459012) (lf 10134659219)) (node (lf 8120623157) (lf 136349911810076) (lf 8120623157) (lf 8120623157)) (node (lf 134704738771141) (lf 7084369473998944649260) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826572574799) (lf 1130512369932877872) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 15101075613) (lf 3506557) (lf 15101075613) (lf 15101075613)) (node (lf 8523341871) (lf 131953610063926) (lf 8523341871) (lf 8523341871)) (node (lf 1810635) (lf 7527136372163099492404) (lf 1810635) (lf 1810635)) (node (lf 2007157) (lf 8707502788712033533960) (lf 2007157) (lf 2007157))) (node (node (lf 15772000427) (lf 85767142006812) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 85767141785628) (lf 57729259986953) (lf 57729259986953)) (node (lf 106994141370981130044981282) (lf 9372026958916594040896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2039929) (lf 81373255860236) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1597573) (lf 2056435) (lf 8707908114877520871436) (lf 1597573)) (node (lf 97318390243469) (lf 109955995164712) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906181) (lf 9297942725255005323292) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 8855401037858544992332) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3457325) (lf 127554355527716) (lf 1138699)) (node (lf 3691405331) (lf 954875284275494988) (lf 3691405331) (lf 3691405331)) (node (lf 53331750412361) (lf 109956397858856) (lf 53331750412361) (lf 53331750412361)) (node (lf 1117024664621449416) (lf 1130531059349127182) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 810733704834072708) (lf 3408225) (lf 1108004269548552272) (lf 810733704834072708)) (node (lf 1007677) (lf 100067101294636) (lf 1007677) (lf 1007677)) (node (lf 103367511432038389123694614) (lf 1116987273641574444) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1080995317913796782) (lf 13154345028) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1026919682631049378) (lf 12080021539) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 136352864600136) (lf 1614019) (lf 1614019)) (node (lf 15101305045) (lf 1135006070466002996) (lf 15101305045) (lf 15101305045)) (node (lf 136905641205941) (lf 8707610875103090622472) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 2483134469) (lf 14093884496544365527102) (lf 972886381095862292) (lf 2483134469)) (node (lf 61026184060967) (lf 878307491996762156) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 9298023790048298139676) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 9150666047623862812768) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797112474035109892) (lf 3506497) (lf 8707908129171172032550) (lf 9887797112474035109892)) (node (lf 134702322573477) (lf 1135023667417153620) (lf 134702322573477) (lf 134702322573477)) (node (lf 131955422757064) (lf 116553870327848) (lf 131955422757064) (lf 131955422757064)) (node (lf 68726792429645) (lf 1130500273559961622) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 963870385950048390) (lf 3342697) (lf 16376332404) (lf 963870385950048390)) (node (lf 1126004373065187498) (lf 112161863598126) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 9076798002144061571222) (lf 864786791201767470) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13577312605488510795824) (lf 1130537660848177232) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1035927981531652258) (lf 1597518) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377247941) (lf 16912449614) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604047) (lf 9371864823832450269238) (lf 8523604047) (lf 8523604047)) (node (lf 66528440148023) (lf 7674737322161552801800) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1105927) (lf 3449251) (lf 96767089967126) (lf 1105927)) (node (lf 105015105872015) (lf 1116999921649516590) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323595) (lf 9372062967922403770396) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577847527) (lf 1130511267736879112) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707908) (lf 3375437) (lf 127555160834096) (lf 918828892453707908)) (node (lf 135801968418967) (lf 94568469331996) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135158293) (lf 1144050653250650152) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507057627309) (lf 1130500274633703462) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14832345229) (lf 3162487) (lf 14832345229) (lf 14832345229)) (node (lf 12685058205) (lf 123157382692916) (lf 12685058205) (lf 12685058205)) (node (lf 1117012018962530504) (lf 1144009971320078382) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 1085498367919390896) (lf 1130537662727225452) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 57727649128485) (lf 17046683715) (lf 57727649128485) (lf 57727649128485)) (node (lf 127008023044231) (lf 139653010145376) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101321425) (lf 9371864829330008408128) (lf 15101321425) (lf 15101321425)) (node (lf 140204310421687) (lf 8781713103371979554824) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13355835527) (lf 3375389) (lf 130851950936086) (lf 13355835527)) (node (lf 62125695672361) (lf 918841539252813888) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854109071898083468) (lf 900818886352863272) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 108807456308923179341512744) (lf 1130500272888872972) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161207443) (lf 3375445) (lf 127556503011396) (lf 14161207443)) (node (lf 450601) (lf 11677319208) (lf 450601) (lf 450601)) (node (lf 121510330671253) (lf 9297978762848117375020) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438324271) (lf 1130533260654116912) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 352291) (lf 3408255) (lf 352291) (lf 352291)) (node (lf 17114341567) (lf 109964048269376) (lf 17114341567) (lf 17114341567)) (node (lf 2056415) (lf 9150449850652492824628) (lf 2056415) (lf 2056415)) (node (lf 68727597867093) (lf 81372987424776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1417261) (lf 963856087936163868) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1134992876326158364) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 918844280381472840) (lf 1876163) (lf 1876163)) (node (lf 8121131113) (lf 7305649320498383061004) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 1597575) (lf 14020088513050675216444) (lf 96766553096206) (lf 1597575)) (node (lf 130304007577741) (lf 13086867496) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013001) (lf 7527082315773431414812) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564549) (lf 9150666036628746534988) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3211569) (lf 7674638259462424887334) (lf 13624254603)) (node (lf 12148170899) (lf 1135019269370642508) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 1080973869248479272) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906726059) (lf 1130485979774369812) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 129756331606096) (lf 7822230220957683957892)) (node (lf 417835) (lf 11543363628) (lf 417835) (lf 417835)) (node (lf 122610110881991) (lf 9372062976718496792620) (lf 122610110881991) (lf 122610110881991)) (node (lf 1974385) (lf 138003206422598) (lf 1974385) (lf 1974385))) (node (node (lf 1368103) (lf 12215148598) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 116561923440716) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 9298239976024551850036) (lf 14832804045) (lf 14832804045)) (node (lf 139104664330421) (lf 7674638242969750470664) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630814725) (lf 1148555360443547838) (lf 1044953870738718740) (lf 4630814725)) (node (lf 91277957943850287122169894) (lf 94568939372588) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 7822338307344378200092) (lf 1679437) (lf 1679437)) (node (lf 7986815079) (lf 137999849668635) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049483) (lf 3195205) (lf 972886382974910512) (lf 95118293049483)) (node (lf 846776247694688404) (lf 1117015865977405536) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728595) (lf 138546787237928) (lf 1728595) (lf 1728595)) (node (lf 110016382146554406048989228) (lf 1130531059885998102) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 172041) (lf 3342701) (lf 135255500439656) (lf 172041)) (node (lf 8389140541) (lf 123156980039726) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509781) (lf 8855337970971087274030) (lf 123709622509781) (lf 123709622509781)) (node (lf 132507192107217) (lf 138004682965102) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 26940786663461) (lf 14362001475) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 131955623329876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 900825483825446976) (lf 17114587351) (lf 17114587351)) (node (lf 69826975031351) (lf 972891877848776712) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1543626759) (lf 3178761) (lf 972886381230080022) (lf 1543626759)) (node (lf 8781442908838841073806) (lf 954862082686738484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301381) (lf 864785690750451752) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781927) (lf 118756382826504) (lf 16577781927) (lf 16577781927))) (node (node (lf 1215997189164187654) (lf 3539277) (lf 972886384317087812) (lf 1215997189164187654)) (node (lf 1107989974220161190) (lf 105563585773596) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12544308438262509879316) (lf 783720898397323308) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104127393965) (lf 138003206160422) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1564823) (lf 3449251) (lf 1564823) (lf 1564823)) (node (lf 16980091037) (lf 139650057355316) (lf 16980091037) (lf 16980091037)) (node (lf 761939) (lf 7084369478396991160372) (lf 761939) (lf 761939)) (node (lf 7852679251) (lf 16846274670) (lf 7852679251) (lf 7852679251))) (node (node (lf 3288670217) (lf 774704902311346204) (lf 3288670217) (lf 3288670217)) (node (lf 8486466154191170060422) (lf 138555109113976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764496) (lf 1135012667535769664) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 140204310192311) (lf 134149546344456) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 7305658333200028598407) (lf 3490077) (lf 972868789983297572) (lf 7305658333200028598407)) (node (lf 11216124835161333661736) (lf 1116998268757762112) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 61028197556295) (lf 900819985864507432) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905372803303) (lf 138003205947404) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1946329093) (lf 3359063) (lf 8707800060372300988486) (lf 1946329093)) (node (lf 532533) (lf 13422362664) (lf 532533) (lf 532533)) (node (lf 9003002018649834406036) (lf 864785691690139692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438094895) (lf 16845766704) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1400995) (lf 3539327) (lf 1400995) (lf 1400995)) (node (lf 1564847) (lf 117660629778496) (lf 1564847) (lf 1564847)) (node (lf 1126021967398977738) (lf 7896107282434980642868) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 112434676557187077582389300) (lf 8707538817509052563464) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 59926403915789) (lf 1080971123422527516) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 7084324429206577840156) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892547) (lf 8855401035659521736776) (lf 1892547) (lf 1892547)) (node (lf 136905641238745) (lf 6494001588452941152268) (lf 136905641238745) (lf 136905641238745)))))) (node (node (node (node (node (lf 90119) (lf 136905708339416) (lf 96766418878476) (lf 90119)) (node (lf 97318390292645) (lf 1144000075715338268) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 6641611578635998052380) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990851) (lf 1117004865827618892) (lf 1990851) (lf 1990851))) (node (node (lf 9740205152082650513412) (lf 3309861) (lf 8560081973902582349860) (lf 9740205152082650513412)) (node (lf 105564995961004) (lf 109964249645128) (lf 105564995961004) (lf 105564995961004)) (node (lf 100949364644900102929465358) (lf 900825483422728232) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136904835899593) (lf 1130538755796418572) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 99516339626131) (lf 3359067) (lf 14497136710) (lf 99516339626131)) (node (lf 532521) (lf 15033172008) (lf 532521) (lf 532521)) (node (lf 65426781003847) (lf 918828887218683948) (lf 65426781003847) (lf 65426781003847)) (node (lf 140203907735783) (lf 138003206406212) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88255274414891845003001860) (lf 1335336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575601) (lf 139650862661696) (lf 12953575601) (lf 12953575601)) (node (lf 6510321693) (lf 7822338320538517733428) (lf 6510321693) (lf 6510321693)) (node (lf 139104664576213) (lf 8560027915313891016712) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1597587) (lf 1139548161054703804) (lf 14496677902) (lf 1597587)) (node (lf 8707709976289488486564) (lf 136347495456808) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560226109437932765320) (lf 9150404801462079504412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 1117009263874179150) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3391803) (lf 972891879862042662) (lf 1155085)) (node (lf 8929043885775664726162) (lf 136352529055822) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078771784) (lf 954875276826345512) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1941613) (lf 1130533258775068692) (lf 1941613) (lf 1941613))) (node (node (lf 12282159251) (lf 3260771) (lf 1071984269159415912) (lf 12282159251)) (node (lf 2056381) (lf 136350985551916) (lf 2056381) (lf 2056381)) (node (lf 135804116164807) (lf 7527091332868290822190) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129856913457) (lf 1130538759688732742) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88859811120682653817520134) (lf 13087801408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 138552156323916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353181) (lf 9150485880549023481910) (lf 16980353181) (lf 16980353181)) (node (lf 9150688575524852891828) (lf 96766150443016) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 10000375941) (lf 3195139) (lf 8707908119275567382548) (lf 10000375941)) (node (lf 105015240155303) (lf 1080958479508570156) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162573) (lf 9371864809538799108124) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798663) (lf 1130481580922486792) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835717) (lf 3211591) (lf 8560226095687728234544) (lf 112711552835717)) (node (lf 1098981675319459988) (lf 1135039060579942512) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16309199059) (lf 1144030862041055272) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639725) (lf 16845553686) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1286173) (lf 3457393) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 100067638165556) (lf 8389107757) (lf 8389107757)) (node (lf 136903762043081) (lf 9150503890549486485550) (lf 136903762043081) (lf 136903762043081)) (node (lf 132507057856721) (lf 2056408) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 26940786663433) (lf 16107724912) (lf 26940786663433) (lf 26940786663433)) (node (lf 56630687948871) (lf 131955757547606) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401457348688) (lf 9371846814931498893376) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204444672231) (lf 1062968268442927112) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 4765048839) (lf 3178765) (lf 114359276273686) (lf 4765048839)) (node (lf 26941189365801) (lf 1135006070465912884) (lf 26941189365801) (lf 26941189365801)) (node (lf 121509793800333) (lf 1135001672419213352) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500738633) (lf 1130537656016338952) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95667109314694) (lf 3244369) (lf 8707800059272789360708) (lf 95667109314694)) (node (lf 4362526773) (lf 117658213859356) (lf 4362526773) (lf 4362526773)) (node (lf 117112149942421) (lf 7527082324569524437036) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298226494919463764140) (lf 1130538757541249062) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1581213) (lf 3416479) (lf 1581213) (lf 1581213)) (node (lf 8523358271) (lf 116560447045686) (lf 8523358271) (lf 8523358271)) (node (lf 104576584825608356753915930) (lf 9150404814656219037748) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577880275) (lf 6493884492663606050824) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154485291) (lf 900827138327379996) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 819740897712603164) (lf 40136939708425) (lf 40136939708425)) (node (lf 942187) (lf 9150548936441364922432) (lf 942187) (lf 942187)) (node (lf 9150697582724241866934) (lf 7305577262904345001996) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 1138821) (lf 1040507) (lf 114358605185036) (lf 1138821)) (node (lf 130303739125925) (lf 100066497314856) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013061) (lf 783712102304301084) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876069) (lf 9150539935839179931724) (lf 1876069) (lf 1876069))) (node (node (lf 109960357789828) (lf 3227943) (lf 1044953871812460580) (lf 109960357789828)) (node (lf 131954281685164) (lf 1144024269602144328) (lf 131954281685164) (lf 131954281685164)) (node (lf 44535523156041) (lf 1080969471201902632) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080992019110461640) (lf 1130511268139532302) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 117108525670533) (lf 3539291) (lf 135253218738246) (lf 117108525670533)) (node (lf 516157) (lf 17046683688) (lf 516157) (lf 516157)) (node (lf 12618104422856248672278) (lf 9298077842039919706156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140203773452463) (lf 1130537660042870852) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 125905692565637) (lf 13087637548) (lf 125905692565637) (lf 125905692565637)) (node (lf 581699) (lf 117661166649416) (lf 581699) (lf 581699)) (node (lf 8389369933) (lf 9298077846437966217268) (lf 8389369933) (lf 8389369933)) (node (lf 139104933028053) (lf 6494001586253917896712) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1409359877) (lf 2089087) (lf 972874286467776532) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 139651063988264) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 864776895597117468) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 9150666041026793046100) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932933) (lf 3375425) (lf 1044953871946678310) (lf 42333143932933)) (node (lf 7852171285) (lf 1008922877850550356) (lf 7852171285) (lf 7852171285)) (node (lf 132506252353741) (lf 1117004865827602472) (lf 132506252353741) (lf 132506252353741)) (node (lf 68727060930637) (lf 9933119508) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14429642887) (lf 3211625) (lf 1099008065946943596) (lf 14429642887)) (node (lf 1466539) (lf 100067235512366) (lf 1466539) (lf 1466539)) (node (lf 135804116066455) (lf 9297978763947629002798) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129722499121) (lf 1130531063778312272) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 127005338427527) (lf 13691805772) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907840344261) (lf 15033172046) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523620447) (lf 8855355989767643299894) (lf 8523620447) (lf 8523620447)) (node (lf 69827109511283) (lf 8560172030501967134728) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 13221666949) (lf 3326211) (lf 90170020102166) (lf 13221666949)) (node (lf 131403519221903) (lf 1135001675037114412) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947084) (lf 8855392004271011168284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577798375) (lf 1130494775062216712) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891447050372) (lf 3424585) (lf 1108004267401068592) (lf 918828891447050372)) (node (lf 7986405399) (lf 1144052852273938499) (lf 7986405399) (lf 7986405399)) (node (lf 16309182611) (lf 1117024657037197352) (lf 16309182611) (lf 16309182611)) (node (lf 132507057823917) (lf 1130531060825522212) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 85837127663780156267462668) (lf 3228021) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 12080234548) (lf 12953559197) (lf 12953559197)) (node (lf 136904298930377) (lf 1080959575597367342) (lf 136904298930377) (lf 136904298930377)) (node (lf 1085498367919587536) (lf 1130538761970434152) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 57727112241161) (lf 16912769148) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821735768159698950) (lf 131956428636256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 193520556802128) (lf 8855355995265201438784) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775440055) (lf 8707908112678497615880) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 13355786375) (lf 3211535) (lf 8707908120375079010326) (lf 13355786375)) (node (lf 62125695688745) (lf 1080971125167358006) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707800064226900869260) (lf 918829986595848232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129453998121) (lf 1130484879725854732) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013707411) (lf 3277139) (lf 1071975471724216388) (lf 12013707411)) (node (lf 4362526761) (lf 138548935098396) (lf 4362526761) (lf 4362526761)) (node (lf 119311307415701) (lf 7527091331768779194412) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826572574767) (lf 1130517867491098672) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 15033958556) (lf 3539325) (lf 15033958556) (lf 15033958556)) (node (lf 12953575607) (lf 136351656640566) (lf 12953575607) (lf 12953575607)) (node (lf 2056413) (lf 7822284277342989189172) (lf 2056413) (lf 2056413)) (node (lf 68727597867123) (lf 78074452492296) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745452171) (lf 107212853329948) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 954848888546983964) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892581) (lf 9298276011418640646208) (lf 1892581) (lf 1892581)) (node (lf 66528440393833) (lf 82472767504396) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 1138823) (lf 2056427) (lf 129751768203276) (lf 1138823)) (node (lf 130304007577765) (lf 109964249595944) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 9371729701549977747484) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258149) (lf 9150548943038434689100) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3359023) (lf 130852890460196) (lf 1006739467)) (node (lf 7717969971) (lf 1008918479804039244) (lf 7717969971) (lf 7717969971)) (node (lf 62127843434569) (lf 954873077803057192) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449976939) (lf 1130533258372415502) (lf 7449976939) (lf 7449976939))) (node (node (lf 954848892909928580) (lf 3440993) (lf 14497218640) (lf 954848892909928580)) (node (lf 516147) (lf 105564659515436) (lf 516147) (lf 516147)) (node (lf 119311441748167) (lf 1135001672419491884) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144046262788374702) (lf 16845930564) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1026915284114751620) (lf 12080930868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 138551887888456) (lf 1630403) (lf 1630403)) (node (lf 15101305037) (lf 9150539922645040398388) (lf 15101305037) (lf 15101305037)) (node (lf 136905641074869) (lf 8781397851398063046664) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 4630618117) (lf 115457101795695841518534718) (lf 972891878654083092) (lf 4630618117)) (node (lf 61026184060943) (lf 900827139401121836) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 9371810766343270563868) (lf 13758980235) (lf 13758980235)) (node (lf 9003074085041038983332) (lf 9298276037806919712880) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887797121270128132100) (lf 3522881) (lf 127554489745446) (lf 9887797121270128132100)) (node (lf 134702322573461) (lf 1008923977362178134) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430988) (lf 117653516173352) (lf 131956429430988) (lf 131956429430988)) (node (lf 68726792429613) (lf 882787994900324374) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1543675913) (lf 3178861) (lf 16510550134) (lf 1543675913)) (node (lf 4362575925) (lf 11677581358) (lf 4362575925) (lf 4362575925)) (node (lf 9076770979996205891734) (lf 9298023799943902789678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13577312605488242360368) (lf 16846028880) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1035923583015338118) (lf 14227767363) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 17046683726) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321431) (lf 954863182198456374) (lf 15101321431) (lf 15101321431)) (node (lf 69826975260759) (lf 972886380290555912) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 7674728322658879438870) (lf 1006706695)) (node (lf 131403384938639) (lf 864790088998453300) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 9372080982320913285148) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911047) (lf 891787497707888648) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3391821) (lf 129754184122416) (lf 1171471)) (node (lf 105015642742935) (lf 95667980976156) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 6641611587432091074604) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127590605) (lf 1130511269750145062) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 103914386137229) (lf 3211639) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091061) (lf 131953475846196) (lf 16980091061) (lf 16980091061)) (node (lf 1117015867454570696) (lf 9298113871936450363438) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1085498367650955440) (lf 16846258284) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2751766537) (lf 17047249022) (lf 2751766537) (lf 2751766537)) (node (lf 1035945575462789314) (lf 136355548954736) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101305049) (lf 954868679756595264) (lf 15101305049) (lf 15101305049)) (node (lf 135805995245751) (lf 9003074032256896827400) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11208417415) (lf 3391773) (lf 134150485868566) (lf 11208417415)) (node (lf 62126769446957) (lf 105558351282211) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028331806791) (lf 1008905279020367912) (lf 61028331806791) (lf 61028331806791)) (node (lf 108807751456828358694338600) (lf 1130511268005314572) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 945853788350218387) (lf 3391829) (lf 129755526299716) (lf 945853788350218387)) (node (lf 8120623145) (lf 12080021544) (lf 8120623145) (lf 8120623145)) (node (lf 134704470204565) (lf 9371765739143089799212) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826438291535) (lf 1130534360165761072) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 417827) (lf 3441023) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 112163071557696) (lf 12819292335) (lf 12819292335)) (node (lf 1728715) (lf 9298023803242437673012) (lf 1728715) (lf 1728715)) (node (lf 68727597867061) (lf 7231799291609604079624) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26941055082509) (lf 963877533110681628) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101424440460528091144) (lf 1144000075715117084) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1876131) (lf 8855355999663247949896) (lf 1876131) (lf 1876131)) (node (lf 136905775554793) (lf 8707601870102859120652) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1204363) (lf 14020088513050138345532) (lf 972885281181564942) (lf 1204363)) (node (lf 103915460010125) (lf 116561319460904) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 9150395794262824747036) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564517) (lf 9298239989218691383372) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3244337) (lf 8560081975002093977638) (lf 11476787339)) (node (lf 16308936883) (lf 1144026468625399884) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 1117002666804314152) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943819) (lf 1130493676355878932) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087519248516) (lf 3539297) (lf 130855843250256) (lf 954862087519248516)) (node (lf 94905178124558540946620442) (lf 116559775957036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 122610110881943) (lf 9372080991117006307372) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856946281) (lf 1130531063107223622) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30239724216359) (lf 12214362166) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 117661435084876) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 7379562420672666271798) (lf 16980353237) (lf 16980353237)) (node (lf 134705544077493) (lf 972874285662470152) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 9463472261) (lf 1148555359906676926) (lf 1062968269248233492) (lf 9463472261)) (node (lf 91277957943850287122169870) (lf 107213927071788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710789) (lf 7896125283639350624284) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047274567) (lf 16846094363) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093899) (lf 3227973) (lf 8560181059691454447664) (lf 112710479093899)) (node (lf 1098981675319574692) (lf 1135030259721961539) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839167571) (lf 139646433083432) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091627) (lf 1130533258909286422) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 153933104447496) (lf 3162479) (lf 134156257230956) (lf 153933104447496)) (node (lf 4094074925) (lf 131953073193006) (lf 4094074925) (lf 4094074925)) (node (lf 119311441764553) (lf 9371846805035894243374) (lf 119311441764553) (lf 119311441764553)) (node (lf 132507192107185) (lf 138005085618292) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2751782949) (lf 14362894422) (lf 2751782949) (lf 2751782949)) (node (lf 8412670170696942895236) (lf 136353669906516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827031) (lf 7822320312737077985344) (lf 1827031) (lf 1827031)) (node (lf 113038991888536552793096246) (lf 8560226073697495678984) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 2617368583) (lf 3211529) (lf 108861718052886) (lf 2617368583)) (node (lf 8781505959783715651726) (lf 954870335466537012) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323589) (lf 900814488306286632) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 138003205914632) (lf 15503777959) (lf 15503777959))) (node (node (lf 1216014781350232070) (lf 3359055) (lf 8560181070686570725444) (lf 1216014781350232070)) (node (lf 1107989974220161174) (lf 109961632350236) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311307530437) (lf 7822203208151649861676) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298240007368016167116) (lf 1130531060959739942) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1826967) (lf 3187075) (lf 1826967) (lf 1826967)) (node (lf 9298023808193998979228) (lf 105565330604086) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 761931) (lf 7379517383576880857140) (lf 761931) (lf 761931)) (node (lf 7986896979) (lf 1130538762775740532) (lf 7986896979) (lf 7986896979))) (node (node (lf 7046832169) (lf 878296495806578716) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575395639430) (lf 139654620758136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 843877) (lf 1144019866924728384) (lf 843877) (lf 843877)) (node (lf 135805189939383) (lf 135249057988616) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1122313) (lf 3522845) (lf 8560036937906308562980) (lf 1122313)) (node (lf 106114751783085) (lf 1135012667535679552) (lf 106114751783085) (lf 106114751783085)) (node (lf 43435743043599) (lf 954863182198259752) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789404873) (lf 1130531059214909452) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3557007381) (lf 3408215) (lf 114362497499206) (lf 3557007381)) (node (lf 8120705077) (lf 13690830888) (lf 8120705077) (lf 8120705077)) (node (lf 9002984002601856041108) (lf 7822284272944942678060) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 110621361578709332567834670) (lf 891820483057057819) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1466531) (lf 131954482479139) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 123158187999296) (lf 17114325167) (lf 17114325167)) (node (lf 1810525) (lf 9150485879449511854132) (lf 1810525) (lf 1810525)) (node (lf 112434528969722038816768052) (lf 82472499068936) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 90673421238059478307651620) (lf 1116978477548462108) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147973) (lf 7527046286976412385308) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892515) (lf 9150666034429723279432) (lf 1892515) (lf 1892515)) (node (lf 1121531563521933528) (lf 7305658327697637818380) (lf 1121531563521933528) (lf 1121531563521933528)))))))
set_option maxRecDepth 524288 in
private def p37765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224294cc57308d54a5e30886768a3f180438d451b8a3e146c2be52958cee0f2c949d22f12594a4611a81a4a51f18043d0523b97662f5c3768bde8a730e5c200923a8a6f14dc2b88538a39301ec8e4528d898a14d2945c7610c62183245bc395116d49fe168927e90c7191c28483cc85c7244443142e185c20ca417152898c4a1ff4348403982e200e2943c7a1053e1ba293fc17324fd4a161188716a50705cc16681cd034e48dc33c488f81ba223c438c95910e14a0630485fb049201cc0db527f8c82018c0d343d7872e0f5a93ec42101210b1e03a83da85870b1c19182c2a34f01ec8d3527b8a420f5a93cc03f0112005c067527782f201240c947ab861a0c1c6ba47a581da0452374c7ab0be61e92372c6e90be21b9293ac4ab0b2e11d244ac949112949ce3bb87791bc549c631f8676833718d40cd44e789ce15f2937c099019549b63b087a2a4d71d8431887a2a4d30ddc16d4935915a24d2933c11105811fa604c80ce8fcb1f942fd87e8837719740dd445186e21142932c0e703d602641165263872a16542cb83c091570c7c45c88aaa4c30264066525f898e1daa4a6c961129949760be81eb0051231602d88c4a4b70b340d352598036183292bc64b07970e3c1e541858062061292ac38f00ce0f324a8c94112a1494e14d8334a4a3013c08b524f82f61964306524d8e3221724b8c3eb12e1492e9258b5b0eea2d42925c7770ef22f020c2c17107d6070402c81851107021c441885f92c2217a924c931113f256444f52478cea49160d292378e3224b2474c91111d1226e4af889a92e348dc4b88086a48748bc47148c5871e0f2c04388c512e3257c42e48f592e225cc47a524183d2096291fc499160123e64ae88f8928b20344a2523d872a105c91dc045077d48e630688150ece15f291bc38f02e6222c46281a70f6a0f324b2c64d0d19214e4b28853246b24542e452338b0a206a1d3c38d074d48c6440922f92be2312916c2cd18f948ae0b88184a45301ac0454763902a1d8a913c38d0c2a0fbc1d3488590d62212912c71503d20cd2105c20b06691d8e3b1857c80730aac30b8039030d488e3ce8828a44303b408b40d58b820e0441f40d181a2003c06a5213a426172290fc59d075a11b290ec8130b7a1f7441e521b8d1212b43ac51ed86ea204c3e0883c8f330d948f647878f321e1c3065219901e1ec44185217868e1ae440f52158b96484e1c2891b123a22d2228c1e904fe097a226c44d0abe1142908c5810b89483e2c786af128948364098375107d20ae2d1882aa4171bb488f411f902220a441587610c56183208cc2830ea1024e08c8011023d0246049800d0121212602783ba908f002c4248846a4131a7c21d43df80f20f7a903c8130f8220f42b8876aa40b172c41a9203a2a6244a439c95d10e50f7e1cb852f0cb60f7a900c627077147fe393863b0cf147f630b8184a3ab0e5c8ea51fb86f620ea279c74d080a1a4a272c4e509e615f28fcc17b0ca606da8e9c0090002474a8fbc2a3066947d62ce8470a3e71e5c40251f185360b728f7c04f023547b619e8384a3d703b409a4841902621021ecc39707b147a61ca817900a200a28f3c4c50af947963168465078147868f08676927f257c49f51e38a5215f28f0d1dd125d477e31a80510779230648888c0a3bb258444151db8ec21f9a1ecc52308060f628ecc40523af19448e751d58a46100c1ee488981de0cd2428c8511111091e12382410669474e30a8677232e0ea28e8c39707b1473e1cb83daa3930e5c8e451598c5e1b8a40dc80d103523868ac88e0a39b1a6438851cb902606ec32c865d1081472632f83daa38f19740dc51c582f606ea8e1c10f021200a28e0c59d09f546fe1cb83dea37b46742e551bb872e197c1ef51b982f6197c0dd51a18daa46828dbc597095611b28dac34d071546ce262850090d7256443548df92e6237a49dc959127546c63b087a0a35f165c23651ad8b320d5c8d5c811105546a64b088bca34f197c0dc51a59276256445f51a3922623f64b988fca34312b4237519f90ee245242bc85711c146768aa891492072474481485590aa24028cdc8c11222221a8ccc34d22ed20ee409883aa32f22f44b0892ea32b1ddc1a1881ca3271a64370519192861cd28c7c6550e2146360f4825a8d2b17bc3f146938d2617bc34a518b8bf6180438851898bde17c4388518790b225b28c2c0a70d4e45da8c1c6550fc5250e4b889731285460608983b70a0545fe8b286b112d61cd44a3c857128d45961a29164a2fb203c2da86ed106145ce1a09172a2f70b941978262a2f305f40bf8334a2ef07a4115514f901e1bb48a7517590220d6c36e882c924320344905173901a164c3bb881ca2e322c443bc96710ed45be1cc839b0af945b625f84dca2d712fc2875169818e062c116516781f21db427e51658b261ac440f5163853645860f483530669457e0a08593029545768aa88b0a2b70a3411549218b26207245bc631077d1c664af888a8e2f1c5c2fc871890b7216c45b4845908a24842f65159929225e244cc9491131225e4b98896a2af131427e49458e6a207c4a2915592ce25928a9c97312e14546053822aa29f0d9c2da8835229b0e148a5c97112e622ba42cc85910f9452624c85ad0b95451e0a085870676052a715c43508d5173e70e84911c5517362e7855b0b99) (ReplayFast.packedGroup 6 0x232975c64f0fee4baa9a1c2a101ed4a7694e83cca68313ec99fc57708d94cf60369180a677239c45f467b8c2a250233cc277229d177e33d85df0cf14ce64968670a66f13dc45b533580de47424b3c7f312cd4cae2e08164a61710dc052517b86ee45ea971d1a907494b261d385df07954a963fe8500a517465c90c5283a432185401d892f23520ea2923c63f0795491602f82330c820692911c8e91265486630a8674894f490c2535217888a489a907c8cd24ad47f630987f50cf5472e8c587e0a32b25d48aa890a919b233444981a4a0ff465484381c520fd46560e681df20f54606125917f8cb206da8b2c65f07b9082e315820a92e319244b849738b0e172227ad16f09e9259e320928292c32034907495f901a45fa4aec641248d256630892c89293190492249418c824c2a495c643254924a60bd91ca924f0e549954925872a4a2a431c38f10c5247603392e282e305c48fe491b901a485a488c8112445243e2d99218921b16748c0414b8282052a410c80d104106260b88188830f05c40c3414d828205320a7c141029d05260a0814887470e341d143a5871a0e921d5c38d075506a60b981a8879b0e3c1e641a582e6069241bc80f106d20ce40788329063203c418490b901a459245cc80d23292076406881c879f0e3c1e7481f901a207a41ac80f106921fe45c887e91b7247448d48ad923a236a427c8ad109d228645688a090cb22b443248a79222229a426c911109923664a488d891a3252446848cf92ba233a469c96711a5212e4b3884a91af259c46b48ed92e623b2451c94111450a664a082988867256421948e792b2239a434c96110d122a64af88a89087257c42145ed925617b2484c9290bd9241e49385ec91e724942f64567921e159a478c90b0acd23be486856691db241c2b348d39212159a261c8f3098522a647684c2914f23c426148a391de130a219c8d308650c7e454831e9097229c18f429991460a62005c84b0015210e421800a909b2134005484f909e002a999c6010dc14cc6325806708f20f2a997c65707ad4ba603092e8a65b01ac44d52ab80ce4aaa163c397058d066e0bc819aa4bf205492f525780ce495a904c399241120ae408882a8073076401c4849872a21221ecc07907b147961ca91e4a4030e5490051d580f247523b5c8150ed507ce0be81f29073204c41c483d902620f241fc813107d06de0bd81b6836b05ec0da443b873210ea0ccc179033106560bc8194832f05e40cb41b382f606ca1ddc39507750f061ca83c08d4b205c3524829902220a2413c811104d2096408882487bb0e5c1ee42a782fe0a9a268c39b09a1064e0bc8192905b20444164921869224821dec39507790ee61ca83b8a38f01dc8e352ef8cb64bba90ec37b2439035640980d4a37301ec8dc51df872a477a8bac5a322e94cae23083bca6530cbc19582dca64f00a42fe81b6a6131d843f541a78c8205cc98481a6845f01b40bd8249036d08a61148325045d4c9638f8670a64701bc8e752478392491a990c657239d4c7e34c86dea63b01b404452cb8c5a4b2a98dc28d22c20a3a98cc06b0111458e1bb916290fb21f418f891d1151224e4568892a593077c96452cd839a4b3298bc50502694c560209228a48b07240b991ff046a4912989c0892623003c073524782e608d43939246a61f48dc33a530d826a004404449018ace2404287530b839a1fcc92d9309a46e19da8e3c17b05b2471a949d2930ce9476e3fc91daa4f7196c93d5307922a23de4b388f689eb1d8c2be80f509a1139e27a84e687530e341d4530582e6069a966c1730c824b32981c35706694a960b992e904764a920ddc07702f60b640dd53018b2a1772948c17325212406480895d12154bfe03a91bea5fb185431d87270ce94aa695488f6a5f71a6c2be52f9875a154a8ddc07b23754bde2df853aa5eb465c938493590ca24d433a52f3926a2192964c72d0ce914b629692c8a5e3224c2f688ad1255138e271857ca5df0e5c03c852f07b94bb62ce84fca40b16bc902493992c224e2436c95f10d9222e445827aa54f189c27792a6914b25cc452831ea5d71d843f048c989022324974c64309020f2a973c6010e294b961ab82bca5c70b2c95552e18082022a1edc3970ca210341ed51a782f6469a4adc7bf12b6224a96fc7d105c1140e278855889ff13fc2b58502a5bb0d3411252db8fa214da1dfc395077d4b66020808891930384438c87111914b5e2f88714a5ab15dc2b98530913700fc044488b9136222a969c6250d214b461928258a59f00fc04552cd8596069a965c39500964b2a92dc17324b54a6e34b86bc91974a6c46552cb88d20ef2233c46708b215f2964c5270af94b1e3e0860ca58b0ffc347495b915a256a491c961124617b2105c6df0dc6208c10541b982f606e2961c7bf129625564af8954a58319441ff86270d214afe04c80e6a57b011c0a8809b0412032a95dc01f01a54ae60b9805924b7192492d52b78d321b8a95ac38d00660ea2959c6990e294ac639d864d0e294abe39d91cca54f0e54953528fa51e1b7a45ec1f10669217e42f88bc823b055c08e52ad82e6192416881a6a54f013c95352ab82e6192c0d352a992ce24542e352a7882a0efa952c8cb25360692951c151008e4882950c00d003a18c427683bea53f08641048334a53b46a4463529b9222)) (q (ReplayFast.packedGroup 6 0x18fc49a54e5874e538e42f8086a9c34bcc04354df8a420b7aa6ec1bd211907de0fb898e9223167c1ab8910a9b702c40a654d98d821b3430654d78c5a18ac27c54d58b7e1f440988534a9a70d742d394a723561e04a5f54d1902e1a7c2be54cf8b0e509aa66c129025e00a2a58c4ad0da2168c262853f075a52c427c8e2b0f0d532e2d7880f0282161c46954c98a6e14ec2628558a98f131429f84faa98b07bc12f54c3872a0e6423554c18b0651aaa5fc6cb0d7e1832a5ec7890f361832a5dc5af282e480c2e44de98b5616bc6f454b98bf617bc3d354b7885a109432891bea96b1b44239541786d6505aa59d19f0b9552c633f83d1084552be3189291077e0c460628158840b15dc2b98534840308141888200a95b12e423750e5a1ca3efc1f390faa95716843c794a6a9531a6c21d54a786ba20a2a52d2090af951be2d3946ea1033e2484981cf2101528e1bf94a18f9209862de883c84bb0984195825c9237160c8de891aa93f1b44235549d897e23b2a4dc70b2921526601486050875525ea4b8d7f05e6357aa4bc2ff05ce369aa4ad32904b5524e2dc949186fe20fa8a5d14b1065523e2cc91aaa91b19740da548b8b0a22e2a44c4cd01ed521e1a891aaa90b01cc0d95483a5de459416e54678af60cd24b4d46712d152062de920ca8ff18bc0cb547d8fd6201aa1cc0f9287151ee2c7881ea8f31d9c26854778ed24ffaa3ac791057d06563178194a8e71f2c41e54178b5e505aa38c1e704d6080aa37c35d235551b62c7891aa8d710c422754698f2220a295bc62b256d46461b386ed0b6a4642a33c8f909b949a60d59268a8cb213448454638d9e1b0c306543f8b6650faa30c3671065517e34c862b0dbd51062da9440a83725bca0d545d86861dec40e545b9206143a47ac4bf0f62137447a8832a8970d6ca255459878614c2a2bc6ef1069515614d82c0a8a715cc23854518c5a0efaa27d15d103d22b61ad85991051112e456844aa89b10c4225494392861ccaa25c5992865512631883bca88f19640da5445a2a620d2a21c1c1213d23ee43f88faa8831bb441a543f8f6220caa1ec3490b261a9c40f543b898a14caa1cc76d058150de2188486a86b01cc01454338da646aaa18c8db0b8946468c88834a6c319549b04899913208f2a17c6550fc150b632d83d691c32384241542b8b6a10c4a1154298dfa20d2a13c0ff029550964ba91551171508e41a88e1090d5086162941f865e089aa0ec58b0eea2072a0dc77512411386270857ca8331ef441954178f6620ca19fc33f0b1202c40a7c105029d50568c4864d0d1d504e32981b4a823236443d4903920625ea991c65b264522b6456896ca81f18cc0ca540d887615f2a05c96b11b2113aa04c4f10dd1501e0268192a80b01e48e854038086065a962c6272589500632581a4a6071e9c3d0829b26054ffe07782a6a38b01cc8e253fd870220f29fdc5b910794fe603a9320a7ef1d04347535189ae4d42477c48710ae23ba9c6c07327194b9e2fd92e6a7eb01240cb53f38c5225929f0c63527c14fc60068198a7df0cd49f6c765054d0476023811ca7d718d402893a0a7d3013431982bb03314d3e1fe934ea7cf18d402883c0a413027490453e58c7e0fb4018861712694f8e35081f2a7c301441df4935926a021a28ec51d0a2e15f29efc4530af9230e023815125461e9426982a911860ea29eec23b08e94f6e2778848a52718ec392847725254e8e3138411124d4cde02893a2a523013c99b49278096249a322c645252149be0a8926ea7b3011c06553d3855a4f4a9ebc07923ad4f5631083a6a78b191401693c4a7a7187c0c353cf8c864f3a9e8c74d08221a3a9e7c02d08ee23129e6c4350d494f2e328868ea7930a6c16f53c78c8a01649e2c23b010e493692681a4a78701dc9d153c18cbe06da9dfd31101154a4e94983caa77b0e9c8cb8674a77700ec1558186a77310840219228a76f018c165930491e323e447853b58c6606629cad395125d4ece14d837705bd492613d92490bbd4ec62b48534a75f17bc8e753ad8086023a9d5c5ef032d4ea61a99176a74f18a40cb48c3918621440c353a580864c62466c8cd07994e8e3298629274306e40db819922c6065a9cfc63503314e7620e8090a73718d40cb5399842a065a1edc06f07b54e5e0218192a72b47740c35393808602229c8c24f01cd4afe12792be88eb19040e781a488df11bc2b68474a41f192c033823508ee483a9c7c6d50ea54bd630a92f5242d471612b865923894e3612b917ea5174a2c90b44eb86f20b7a271c4eb09c5476e32e91daa7171e0430651db85b2476a9c4c06d25b14e1e1b7838aa70b00dc22292c8a70717244698914a593129447288e3235248bc964538181da47ba9bfc29b05794df632e81b6a6f707c43065379925e19c29bbd24307954dd627b83c0a52b18fc30a929481371a8404d81f2a39719548e553738f2e13e29b8d18912c94dbe32686230e761a329b6c443244d4dae3a18964a6d3189432787f70d194d9e2dd85dca6cb0dec19a5363846207d41435361a3161faa9afc59910494d76308872b0ce14d6e32b91bea59b018c96653598b2a13ea9abc59708d54d5608580f6a6a7184c3fa8676a42f00dc90b53518c3a0ea29a7c4ef077d4d36022862707794d2e14d82bea6930114037808aa68f0a7407b534580da) (q (ReplayFast.packedGroup 6 0x58bea4691b9036601dc29b56238536583c8b188152c4557368af892101f257320ddc5c1070206eab16c29d01da0af2b15c33d103958a63ee8840ac4f1e44a5356258da650d2b11c29b22c60ddc40b9572ac4319543f5557186a655c415e561f8daa08a295dc0d50e064aeab0ed16f023d57b632e9590837706ecaf69590ac371b4441554298b6a50a2b0cd3e12c2f15ac2bb8472ac2b05fcaea5613903e461caa254538ad2514ab08c81703da0cd2b07c353031a1e5415f55cf8192573ab06c18d0f2a0b0ab05d43905222292b04c29d22c158162c983492c0a052aaf1c0e52bc50c460868310ac0f4cb40b25605a30e2482b01c89510f5580625686d50e9d57fe1a986cf294b0634116415582aa0324a5255fd80ee06daafdc7a1058146968d286bcabf3041c0868028abef1e8416155f5a2e20e12af9c59d2b3557c61d6846ea4cf0d5493355ef86a60cbc1598224925304440b741bb837624a403986fea5af17bc96b55eda38a24a4af5c07702c957a636d9576abcf0cbc192937aabcb0cbc19282beabc7038c01455e1853e1daaaefc2bf058257760268196abb70d8c1c255d9853e1e1490355d788e6103c23855d5853a00a2ae8c70d0e1e0dfc40995d0aba71e5440055d186a645848bc829f0c1955fe2ce83ad2afe13e2ae7c5a502b157363b682c4ab171f6cac555cbab42003402291bf0855572612d95c104bd571e21a843703e557160f78262a6f745e49bd8334ab8701249d355c180e606e2adfc73f01a956f63448756ab770a7c19a55b9872a0e5c21155b78be617bc3f355b5aae20b12ad9c33522f207b430655b1831a08a2ad7d16f24b956b62158423008a4c62ad5d3190dfd56a6496922f25d1569e02583c0ab4b007c09a55a3833e428aad0c42d084601bc8df559f80da06caacec0690dfd566e1d6846aab33027c0f95597a7fa545c06a557d8b3a55f2acac65503da1c52ac9c94b0efd56462e08838ab1f04440ac558d8e1e1832ac5c7d50c1956260f693ccaaeb1534aba5587924203e43b684feab0b0d64064822aab071f2c9fe558186f20cd29ccc049273155fe2bb846aaafb05bcabdc353022203240ac547b8d5e51eaabcc54d022255d2abbc3af0c6d55d61d684feaae71834ab481ad05b955c6197822caadf0acc116556d8ee2248aab5c229045a07a414655698f8a1f3c30644eb853613aaab3c35305020634ab2c1e9044d1c1638287090c1948164079204aa171904a85549987325262464c06111914a4e1f49292a5eb0fa497a528b87de4a2a9e2c05f27894a561f29294aab31e5caac54af8c6252baa2bc36d28ad558e2d5916aa64b18ec992553f8c2654faa87c05b2a1d530624894c0a96b168ca5a54278682509a9e8c62727a14f960ed93e4a7bb01649ee48a78726229a454c3931151228e1c988a289870e4c261429982ee0a62219c391086555861a294daa8330daca0c543586ae50d2aa2c3492a8955060379540a7ab00f49ea540180ce5002a2ec58b28b94b1632892c4a6a300ec9a851db8a4a476a9a7c04f269d49160e49244a4f70e5c93d486380ca218aaa1c2b72a854dd63189374a73701449cd548f86a2523aa53c5a7294d4d3620c934ca2cb01ec8b2419b80a2066aaafc583093e172aa6dc59129b555762c3955b868217248cf94ce821f043c0ac55598536499aa1cc3490b2621dc8aa814b28722482aabc58b02020d240a554198b665062aaac5b906f620f2aa9c597095e1772a57c3b90b4a52baaa8c5af0b9125ce2d58972aa9f1c2c06a4e7d9cfa15f2aa6c5c92a97480c41953fd8b824ff22b3c4310b12159aaa4c55d0ab60d9c3d8945b106550d63c888268133096c12f80992869507e1a9941f057d551e19e941caa8b164c0a65451809e139ca28532b8dba20aa963c7c7258d4aee1c085c101aa20f438392c68dff0e04995446588ae11942be41578d2e1bfa08ec04702ae4aec08e554381de4fb223ac05908e9550620392cea6eb013c9ba53258c224c928f5c06b23d54a3e315928eaa7f18f43f78676aa7b00348e7553ba542473a987d30f034954e616581a6aa6f117c36f492b80ce24aaa9ac6d5019954ce2228b62a4b3007492c54f1882253c2a7bc47729ed4eee31093baaa63040c0808ad8918b11e4462552f80b22572a96c43d2a5718541d3552987f653c2a92c3fb2a4946f68de881eaa4f467440f552588be477aa8ec0492a39548e0269514aa430144a8a551f8e7e196412592b2aa031d243299500aa3b18bc1118196aa371d2431186e2aa331d2431193caaa2f195438a5515842e51faa89c041022d544658980b11699543e1f383ca9107220c915550da6760e9aa85c611039e19d2a84c671232e485aa83c5930692207a9e0c07b278154162c9881e916722544594935805a24d29e7c3eb279d222e11a888b0c89540e22088ecaa03188c34754ff8f9214c29c2c477000f111400352b18d324ac2434cb8915be02c458c40b7838e192c462400787c600dc252938511ca001c43480b6a9fb1e043b554fb8f0220a2a7cd4f929f62c5c1358b80a9f709a41388b24a9f32cfc5888277166153de32188c4a7cb016c9f247a5809e1e92a7ac05b079953ce34c924ea9e318b422f83bca9df1e3c41454ed84763502a75c5f90dcd53a63a084b4a9cf025c05b468b8c4a1ff4345493580b61cb430881e107da) (ReplayFast.packedGroup 6 0x188c3158800af67188c8c953bba3364eeabd8c6330f455ebe16a8334af5b1cac86556e18702204c1ae96e0af530e04ac194a102694ed6bc497a685ab0b54bd44199a76a06643178826ac07003cb0156638c52598abd5c6d90f1a209ab6ec81322f25b72bd4c0f32f4f1da4153414f868216340a755cf86b2573a087c5a106b2030c08756f986d65be2bd2c5bf25195e8e1a894eeaf4308ec851579f809a0892bcec13125bd5e6e19e881eaf331f0c2658530a473196c91c5797820645b2bcac6d52b095e4e20e92e090430d0c410451f8bf6147a98fd189263d4cae1ad932aa9f70d6ca7d579186b60cd2bc3c59d08e65e1c238578f8c5e1b7abc6c0a1087558761c0881322f258748d5578ba7da5e2600f801901cd5e1e1d684b8af0b09fc8da57838ef245b2b0ec6c72c395e063538228aeff0a8c16e577d899e1daa984c80726122022bbdcfc3207604dc8335779902a0a9419a575b8eca5d6ab7cc5b32df15d5e3b68820a2bf457c49080f92ead5dde43b9744aeeb5d148c3945cad3b5a7435e5773ae8225d2baad1f9100d53be2cf94ee863b0c741489754aee3039c0b251b586e646d2bb7c6d110495db61a89386aed75d7c96354b5872a0e64b9294b4aebf168cbaf57698dda20c2bb3c7610fc55d961a8973eaec709941c5576186a220a2bafc6d70f1a2092b14c37b2c514e2e2d1882b10521b1436b938aaebb194430656af8f1e2092b01c00d01cd536e1bc96aea8e351c4b0194daaeb7167c3d3575986a258f2babc76d2d7d5d061a49740a7c7094c9f1575585ba067411e574dae9a5d2aba9c54d10115d460f49177044e0124ba7c629033157c625695f0ae9b21fc4b791728f271e4c3c1958cae97164ca1357498f262022ba3c74301a95d161a0858d020a052a8c2c3490b2621dc8aa9545230a207aba1c36b28814e7e028939eae8321dc8aa915f055e2482b9fc2832c895cf631287a2ae7725b442c9426ae73004400c8088ae6f1e4c30656718b260d24b389544ae6b012402382bcae670d9ca20558d8e1a5632b98c617030d5cbe0068116ae5b4884b7e572b8582013415f572982a24fd2b93c017001a033ab92c023002a032ab91c3570f3a167c41651c1876e044c8e057218b3a11cc2bb8500ae3f5bf402182bcae3b0f849ea571b8ae20592ae2c5fd0caa57140145719839a3e62b8bc3d108555c560f780bf26155c4e31486250585430e23c90c2ae2318042fc87e6ae1f14fc262970d875a4702b85c12d24d15c2631586e0ae0f0434b82c19105855a3e33e968eae0705f40bd825aae0316f442056ff86aa563c08893f4adfb0af4b678196adf718bc37056f98f7a20dab7bc29b0f2a1e14ab948bd902e22f2b7ac4c50a7e16741d684f8ade717e437056f1825a049c01456efadca01dc12c56ed86e25bae1a5838aadd31674b5f55bb902a56eab73c04700920b0ab72c25f04b219640dc56e386ae51a28f3c59d23cd4f8e04f93e2adc345e4b6fc5a728de587434c80d4adbb168c41586c52c395b6eace808a862316941aa8310adb34b6444d81588d2b1d8434a87a09207240c28556d7899a15f2b6ac3390709499e3ce9266ac6f0de4b1b56d3824a516ab68c79724cd5b263cb85a12d914fd6b6793f5057951ce1bd9472ad9f0af431982c0ad9b01e409a558185365602b65c2bf066a06040f281fead930444b5f56c7857e18bcaef56c5868e5072b61d5c70669080eb018202ad8318bc8c95465826259d20d1c367070906860d181a128c95afe2a09156ad7b01a404456bb8b7e0592b5cc5b111be23f424385650a1d5ade3448808ad6b1d0c404515da2ba0e12b59c7ad2c6b0a6cb1a56b18b3a11aaa0dc10128355abe2df813102c95ab632e87e2ad5721644bd56a986ea0e2ab53c1d9213d59c643f9670ad4b15e42b784faad4721ec44a8200ad4317048b756998da651bab47c65d1001510e2c69698a10f5a3c84394431f415a7ea37816ead1f5a3c0e781db20f556be0af812d024e56baa11c5b528455a7649d8930ad37163419d96998202052ab4bc1af04c55a56034806d04b15a4e19782b5044d587640893fd01aa170432a961cad233e9c85181c121155a3e7c181c31f1d5a36080916cac730d4c0c59638ad1717f43018710ad1300540138116ad0f4b640208019022d5a1632c8712ad070d4c3cd86d9104d5a06329868cacff005c0d9567d8692457ab3dc4cb0f861e14af05679a38e5642b3bc41f01213ed61f28fb4aceb0a6c16d56738ad60562acec06b2b3957361a495ccac9f029cb2750319f4e40c409b9054ac270d242c99612ace325bc4105535aa6a0892b37d66d03be3982b36ce5103c63bcab35ced503963942abdc5a12af559a67a881d91da5599e7a881e31cd559762c9955702025972b32c65d00e606dab31c68d12ca193c41d56618c9e1f8aa0dc34922be21fca0d565f89a215f2b2ec8fb22d9596eb2881cd03963f4ab2cc36d287d595e1598334acab10bc227565383160b0ab28cf9903ae420ab27c8592a894c4e0349312ac9b41b409d8fccac970a6c3e582dcac9301ac09a564780ee4602b22c3710715590e035964180d20592986c06b261958fe03681b8ac7b0dcc1c548c3807a230ab1dc37d22c1559e3679566ac73030c11256378fa258d609882deab1f1684ac756338b1e111c40f5339908a4ce2b18c00d0365)))) (q (q (ReplayFast.packedGroup 6 0xd4441352a98b0216ac954916ca2af165429e9156a9af164c2e2919d12414beea6b86df102e4beac0fc2772da95fc6aa8954d122a45543f8962a887f1dd42c7880d097e16ac9088913122a23dc8aa84d9103a206c189843f11d95f0e19e82770d62513cb6a57698f2260e29ecc4990dda452439ac735128e246241dc587303e609c2c08ae527b220ec56e976915e20d9cc388aed0f1e45d456a83392ed62bac13b919107095dae36896aeaed3161c2c08ae5304e26044c2981f296261c457654b1ad5e4ff4362976a9077161cc13981f06a220ecbdc8af09077161c2c08ae529621314c1397a315da607cb69857f1076170c25c83ad0a7e13e43ce986ea963161cc13858115ca5e8c576981f2da62bac9ec855b15ce1ec457194b12ed15b4e1a8961aa40f5b4ca0c5191af8622d241dd3d90b0e16045729827303e2b8cbf8987115da1e3c8ba8ad515d65e8c56e827713022614a7796af2ebe432c19183210d4e1b14145919115e24b1c903958d107561c62c398270b022b94488986f860a2b62c36c3832fa961ae32883d6afe361ac2c398270b022b94c0f86d115aa5c8c56c93d90afe209488b84ed2fe211bc21b80cb009242340c18ad2b0d7609c995981eb0d350a4a58d2030b994f662c3858115ca26044c29827303e15fc24694b115c6126424a8aeb15be1b441d697f108de38ac2bb84370f0e14048ba93d8a963161cc13981f29621b44575986789322b8aa58d4b1091a161c2c08ae5304e607c5718499092a2bac56f83ad0cfe5fc4213846f086e00fc99580caa963161c571848d0b0e16045728981130a609cc0f857f093212545758adf0da252c41d6846f1c56619c32b8787237e45d4c2258678da211bcb0d835b308a46fc328874eb0cb16ac2e44969a8ba1dec4b4586380e647e2c30c36d2a994fc60da81b30bde4fc2b6fc35d2dbd55e63cb9578b0470cecc1157ab86b65eaaa14c36d285155661aa9558a99f0d04a67577d854a5df204cd703013123d62d988f4a5930f8c964497180ce25c28dec5852379520e03c94829a4b0dac69254458b5e51142e458478a46611ac2fc36706ca0d8c698585d9f5a0fbc7e2585b868e2072c2cc34502993e1e0ef81dd03a23e1ac2bd46d17f9608e1a29822a64f05ec993585593e628143ba8a00ad6313bcb58585390ee555ac28c6310781613e27682c0b09b461ca36584b90ee5514053835304560cbca1c5151a87255141979150b09351b458b584780f20f72c22c017001a032ac21c65f0c19610627e84fb0f3e012c1de55a788d2569ac1fcafb30270c2c58555a9a38e14c2992d5a92649601ec0390cd03c63e7a31bc7950c6d56d6ada83ba8c6f063431b5811b0223eb4c098fc4afd75fac280583d8bde0f72c1dc5770ada13f2c1cc357105950c6a18897ab06f552c2e55445a88a244ac1ac5af28c160ce1948321057d60c602c8966b05f16bc1b3921481e303c408b581582f26052c16c5a7105960ae2a6842ab053109c1ca83af0c1959be1b39204acdb59bcb36537d80e64df2c13c5850b0e2bbac12c32f05365722c11c3491a056086008829d02165bf2ac7c3552b1d4d562649354b03f161c2c18ae0afcb0a7cbf2581d87e6438ac0dd3e1042a11bac0cc9af093626aab37c1dd2cdd602eb36980a9f2750e448a4f8f9f263e3ac0bc33b02996046c0890eb07ce4402c0ac17d044d604e1f28fb6b0230fb41f990dcb01f160c2c08dcab0173bb47288ef330163baa0d1c33d0345603631786e6b017016c94a57c786aa57e4b0a97c6a6fb52149be93c8b013160c2c08b9cb00f07740ef8fc4a13b3e740e5909cb00b52ec5b158038c4a18a415f57bbaf762ddac00c627077d5ffe2c285811bc5379e3d987bd1bcd45761b3915caffb467440e57fb8b0e160c2c08c3cab6b0144ada57f98b0e16045f7569386a65a4abfbd4bb15b55fd61ab94bd105955362d7954cafe70b343f98c829f27077c0ee81c51f255fc62d1846aacbf0a74198829f2cbd5fbe1aa961505820afc0bc95f8afdb169423557eba3be0b0a9aac29d26a9500e3179402a9d717bca7557e9a7361402bf3c5850b0e160c62257e58f16497a274c5850b062e9a270c4e909c156ce1a995b298a316142c3858118a15f8e6e88d012ac230cabf0c8772ac15f7e87c911107da3ef2a10c35328415f7631683b8ab4f18b4ad357db86420af2becc06f27594d96409829b26c903de0ad80f6a11f423cbec81c303b63e42beccf85039e41f2847d08f1f8a070485755b586a6012c02795b4a13f18ec33a4f8fafb2427c0f18f8eafb3072c0e68fa0afaf17ec26857d58b8605babe9c07100e659d2bddcb3504d22c6a62ed7bb18b95f462c285831ba55f2e1aa95d5a2f2575419a573792362e1262ecb312e6e5f2c62e57cf8bf617bc3d0515d867a4574b1557cd83925002be5c26715f55f262c285830b023842be3c159005215ac07b57c5860e0bc457c502f9f3e04f481755fb85821d84b6795faaf87236c2e657bbaf762c441398af4af830ce419e8b28af7f16ac28557bd85f22d7aad2c0172b495eee134826d15e55cde1338b168f071e0cb9b5171aac245c4b6a57b987025b72b57c59f2d5d5a8e05886b32d465582a38c0b10d6651c2bd7d7af02c94adea5392b728dd5e0635980b1040154161a4887722aa5514a8280a72f015ede3b68828af6b) (q (ReplayFast.packedGroup 6 0x3c6632d85210fc13a4630a83f32569191677792450c8a3ccc78c93f91d213c9630886131eaa3cd4a928f24b1632174171922f1266221c2ef85050fda1f92c57c81706660cb4409865727f2096438d4ec583ea60cc02c8ef30cae3d2c7628e7f04463d24a4bc72311153b16c1986571e9607d402c8ef306660c9c053822b111654943948f2e9b871cfc7624d9f8f623d8a6b5d4971b3e35ac1768dc2b15b14943f0575d902e20541cb975c9c7b012410a87e8828b538499f41438286051471e8173109962ae3a58ec4b147205c2bd85750ade3c4478083972471623630a8f169cdf00b40178e6e9d5360cc32b839d3156628cc46813d1d5162ae38f8f3b311a34fe09e8ea69a7b34fc3768d3cb15311241d34edb9db63b5c76c95251dc1629e09d8ebeb14b01644a04ec5902e204476258a39e3a3c1c79e8657306562862768e5e9ebf205c408871d0e3e398c762c2172df53af602c8397102e2054409817930661834307863331423af476287eb0a42628a762cec51ebe1fd4a9c58a380b220542ba88130af214d43f187ed2a723aea75ec13b1d79628640a881331423d3c3f585211e71628640a881307e63c44783989f8a421faac4ec3ed07e63c02c4dc6110e3e19cac4cc6ed1eb9625e79c83ed1cbd625679598939e2e0f9c73558919cbe3c741f38f06b11f13c43d0588d8c6a4d3ac43c7f31ec5620e2919404b0ef205c4099876b0f7151c29858778cae1c6ac3ac6550e3560ce40b881502f20e5431a860caa53177c8ff87311ea654a47994959872e205c2bd88150aea15bc0bc89592472183431c865730663c3478887f323fd60ce30a92fd0cee1fcc7ad51fd9ea64bf478549598c5e18cc4ac86411dc23b9439691fc92b325649a98f54afe33c7c78483e71cc15dce30a86131e1d5d469f084ab27cd5436221861b2a1a12a2b97c1c900ce4582b28c4af01a2176c80954f180da4eb2a34c63122ad507e24f86af23794f469e88bd90d722e8a9e8c6b30d622e9a99fc61507ca49c299bc2b327fd4c3e3208676a59f0f8c221861b079600041d352558b3a4cfc28051618c824c3a8a5c3670b0a5fc28a1c6ef2409425e36a8754a09b0d1c35891bca05b0d5c2cc94689fef0404b3e8dc7a33e25ca6e2c375107936fe019861b075136f620e92ce9b770d4c8b096110e29357e6af91069b071ca44454d7385924aaa01fc7fb1ae600fc02780451af136067e6910707d6445a6bccfcd027a411267cd6510396620a01fcd73001a193c1f087fb007e473c62cccf9220d00fe6b982e90c9e0f8434787f70ff61d1c3a68d79008200fc02182c30452424486881d118b235f615582ad2099316662c81f9226135e632783e11ae600343fd8d5f239e441a6b9c7fb0c9e0ba46728d7307c261d47e64d7387c21a3c6af871d1f9a3d1c1f5805b222e4e8ca7893d10e82404c89890d1226607ec0ee8b0115e6222c24082292166409c03993369abf3f341f390f299f343cc1f19116831300d4156818899cb0f840484c8f85921c649554c87842a4e6a63cc059038e021a615c2152b85221e325925485d361ec08ec6270ff643cc3fd8fcd0ff61a1cc3b8c79110e188c31486870fee0ba46478dc5190e51bca1a96af2f56209cbaf8c2b1ad636fc67c8dbb020a060c05886b3205a04747fb4c8f85d231e431186870ff6339465097ab2ebe317c6478c9299cb1fec343862318f20ba417d8ce5286a0c1c6504ce59b025eacbaf8ce51af2323e359913085d331e444386230d0618a434387f70ff635cc1748c8f1afa31d41778d5e9afb323c3fd87f70d0e18a43418623110e31e46b982e905f60b9c63e4c8f98f21fec3fb86870c521a0c31188871ae60ba43d687d10f96323c6be82fb194535f63d687f70d0e18a43118c790ff61a0c4438d7305d21f443e58c8f1afa0bec64c4d7d8ff61fdc34386290d06188c4438c791ae60ba43d687d10f9636f4647cd8318ea35f413c8c8e9b7b323c6de826504e209dc13c8c6d18be0d64ba84dbd8b66323ca3082792ee62fa2174cd6b05d21f2c6e38dbd23121bb484b82ad22850ba66438d6b05d2367a6b9cd732296367c17a8c86a2970a6cb078cf90d6244c26b9cd7305e20c1c3d68c7d0fa21f2c64c8c8f19453706afa91469ae7099413b8279283e317a647c3670b66452c0d14c79910e1a0c3438c79193a0c1c6e04c798ff6189c8798c8f18f21fec3fb86290d06221c3278d7305360afc19398332122074498d90d09ae74244b9781bf2c7e42ca647c7fb0d0e323cc3b8fcc991f1a0c4438c8f0fee18a463c983305861a1c02082f11ae60c1c6404d73811e01ac036967498f31a0c44398871ae60c1c63c588b8b3a11cac44c5af28625182c43c3010d06221c17e8c8eb10b12e488b5883837e3e32c40c5770ada13e2c3fc5710bb961f65c9849b174561ee3438090b0f307740eb9088b06f16bcc1b58738b3a13e25c4c4a1171161c684682ad2241221e44386290d0e1fec048972fa122075c7e6519b80325cba443c7fb0fee1a1c31486830c46189cc3898730c1e10f48799135233643cc3bd9091087a00f40c3888711824f54c3b80911f9961de1f398758276441c977906ca337424489a803d27a6466c1d55873b0e6327464986af226161ce57f8b090d5e127425a9112b0e31fdc3119827161961bea598148b073165c94c85dcb04f) (ReplayFast.packedGroup 6 0x183c323838f00121a5c3b88f091e1e19c43ad892f125a248c91781731512288c43192e91dae107475c8e8f2bfa0924b3647718d2e253c55c86331bfa183c323838f00122b243d68801102237fc5618e370a7e38bc7a88f610ee24ce26fecf510fde3d82564c6330c1e2ae44a780091ea21a5c323838f102619c4496922f127e218c9748ac9108a1d6c7618e9900e237f43db8e0102ae334c20e82311cce06dc0e78ee49bfb37f4a7a841d1ccd2b263238671125e46a40028ac3151254ac2a7843d096d2ae632387ad129e0f0c1c780090aea15e479c8f070a62185455c862f0c663cec79f871f0d2e1d6c3f78671125e248c4028ac29573185400488170af620542ba856f1022204c2bc81790c1a25fc79d951d31561b7c73e8ef1087a00dc39383a715922ae48d487b126f125fe38f869712fe2b2455c87b10f6e4ce24a7c94f08363d1a74ec1cb257137ee40a881127d25a943d04d2d889239f2694cf1122821124743494f9a5237ec696874d129e12d2696c6291856002440b8333102a0cb40bc8e9d142e183477e865304b634b47744e9d9d3a194c762cee9038e3bf274ec6290012205c40a8179135618326fdc62918563d72698cd310de21bf47004d319bf61bbc6fc4d2d846a31b2694d6771cd53396340860c80130f84672800923be34b2615c64d27ed253e641857b0ade62ac61584728013339400483e1129e4f84c4a4c838af615bc236951d08d5253e6728009312a34a44a793e919ca00241f09833254e193c69884611906200c3494d319d3a3c72694c94f0c520f8469486930d221934641951d2b86085469893a30ea93a7672f83eb1e5934c66728d2d80126252641c57b0ade320c9cd846d0e8e11ca694c94f19ca00242b785791a524e7c95298909a530c9c19887970581320e199857b064e15bc36a84710e9a08aa4a7c94f19ca00241f0832706625fc478f939f27c23bbcc4b4a2db13a39641f28e54929f002467283e1064e0cc45168e5907ca397c4a78e54945b00241f0832706620fcc1f68f011e3a253e8ff939e8ccb249c8ef400987c21994bec8008929763140bc863530863b7c9cd8ef3038e3b12493c57b0ade548464384708ccb631c69483e107ea199433481e30c8919a633387f30aea0e5c0bc856f102e15ec31a92391ec5199e3f6881510263c1c3f98f191e2119161cb83c3102e15ec2ba856f02f23c5c9cd8635273e60cc8ef93e103ea610c91c82a90c72195c21e84d30cce19147998f3d1eb613b47ac875b0efe252c38c927f07b23b02322d8330c7218d4322867331361c743938e9d2a423d5a322c05923be10f49cd81f5125e24b449c87190c8a1a5c38f86bc8c8b0f0c3348f312a421912334c575072e05e42b788170af618d491c952522823cec93f83d91d7d199e76d8ee30d2e1c7cb4e989a8ccb34a41cb83c307c2205c2bd85750ade05e430786690c22199cc2192391db63c5c1968331273e4f84792879709da0b747a085e9859a320a004cd29318a0f847308e5527364e7c8ef93e1001219a430886130cca199c7318e670daa1e5c66740099a523954c1986571cca15d41cb81790ade205c2bd8635247239a4c218e4f07c24f8426991df087a18e49cf82a9273607d4c628e6110264bc42f485eb124e396c3928e5f09da399c3f7877f1296253c4a68719127624bc35e8d310011249e9788d291caa60cc32b8e650aea0e5c0bc856f102e15ec31a92391cd2610c72783e10c724e6cc628e6106660c9c4099525124e34b4115893712723d7c38c892f039a002600493050ce61ecc51652f182f234a472a86353086393c0b998330cae39942ba83970ade205c2bd92391cd218e41f093e1318a39849788e5b2a4a34b4731893b0d2e23cc3ad98a11ccd4bc60b983e127c2134cc198639273e0aa43928e5f09da399c3f7875b0efe252c4a68845125e1a5c3398d319cc60724a908e509a5b60cc32b8e6523be10f49cd81f50c6a63147308333064e5494493822b1cc63d7c94d4d29872e205c199857b102a15d4196856f10260cc40bc838d318e18541f998c9308648e430686390cae4eb402a807900ea01bc1ea8e4b05ca098c7238e4f1cd23994168823b02e634b46948d3103521bcc3db92f0a75b631c1f983e1275a39aa635ce651c9e0ccc196825b1ca2072463558c9b18e0fbc1f983e111265f6472d48938c6618bc2f78615071a0cb419882c7275e015403c807b00de392c7278e5f1cc6399c7238641315e399434b823b112639a416d989e912705cc3ad82d10bda224c0d458c79ea263160bc86292eb931ae11a8c6ab15f205c4098657315e1d14388589f902a204c32d989eb187469ca6f9164b183197c09d8eb923aa3c1ac5fc03326d9610e40b8815072e610ac5cc3971e5554de8a0813b1e764a5c75f46bb927255b435d533f902e2044b7d86df044610f472280372a554a5e29298b8a3ff4f84777c4ef309d3aae40b8811252e177c38e8e391d3a47fc79995371ea53a7640b88111dea54dc7774e398e621c9477b48f180660fb431f805b101604f409d8ea51c723a748ed8eab0fe64cfc94a892f125a46a49178e912a5653d42c484bf09ba10c42d888f0b17b4cfcc5dd1971d2162e640a88130cba0b643f558b7902a204cc5958b58c7e4d4ac59c65d0fc14d461f29350a48b205c408871d0e621cb472d95371cc5))) (q (ReplayFast.packedGroup 6 0x18fc941871d0dbe3d5a032c143190600242b788130af23ac49f4814509a613e44058065006e11146498a1b19660e942a6853f0a9222ec8d48caf195232ac38c892f0f62288c54483a10c7e4a2c24c8ca49513205c40a881102f218a4306864f0cfe1b7c8a04a23801225fc51183a190263d3cc5b87e51ae63b7a032c80b1d624fa42bc856f028a13e42698143190600241d08a8900ca110c1d191a9125e3d444bfc63f0e564862032d3e91bf60e8454484d3009a00244bf80910a9a15246ff951d263201926ffcf490fea18fc65791d31996124494a497f92fe398c7a487f5317925fe004951d1c8a25fc73f4dfb9eaa54747424a898c2a18747a643a189a64fa45118a89074228bca8e861d1ea92a262ba832d08424ee4b2092e0945f00241d0951d1cc6016c01994e32569288e3148009102e205440981790886324c50d8cb30a9a14fc3068caf1952193c6cf497fb17662d24a7c21524f105160a2880b82863cda3b8c03731510516758814319061dc42218445028a202c478891daa3a3a22478c6290012205c40a81791d024e6477a88f10c1a194c3268ee11203483c7a948f1942e108479d480b8c52002440b881502f20e84a8e8e63006653dc7a9864d131218321d0c6290012205c4088e451d0200cc36f873b29ee3a0a0a2c44508864fa4004880b192e0e8404888f11d0a39fc72287f500b60512478d51d1cc604ec9518ebe80cb3a1473f80651ce1202e02681430786109c4789739022d01963fa80652a724a4c4058e73271a3a0a478c44527d20134044805500d20544405ce851cfe39b43fa847925291dc60a18c8315fd08be3198dfa834f398c0f08ef4828700243b8891d12fe050c7838f410fea069c0f181cd03be397c76e8ef10cba62ac99e822f1e763cf49928e92834f1fd471f86130c7e202c9a9892f125a46a438c922f26a224047528e5f034e4e2476e46778de61bb4511956d1981069e03392cd034e221c75d82c90a0a47aa0a1c97f123a1dc40048677083a23c473586130c7e4d4c497892d126646a491781431ec523c633b841d129e599a0a1cf1700b60e3c405813b120200cc71d9297028519de4bf894f0cee073451796668cef25fc48e87f51c863c5c2ed86130c7e1db43b880091016204440983310cee32846518c9b125e24b42c298612a9a46a49178c6d06d623c44808c7d009a39acb85808a923b25fcc4687710012202c724892f125a46a438c922f1e8e37fc7208f0f1c6e24047338a891d86247471749018c7e00cc95a813b29ea543c1d384bf0b6210c42c489009bff1dc400481790c664fa47008dff1e223a8c725841d027a3952725d22f0e32205c40a8813142e328c306865d0caa3b5c78692570dfa50026ffd3e90c66002440a88111c961e8426983a91d2200ec6ff4e4b8ff23d8a431c57b0aea15bc2bc98ab10c539267a3863f001220544088f610c664fa470086770fda1e842698f171d6200ec1d488bb0e3204f47358a891d8e2474517ca2f1dd138063b881e3039a38049f48a2f1cd239248ed81391c9538de0f181cd1cce38be5178ee49c034e747274dffa73a3922696c065253925066508c970ef631d2431cf3b273234b23b8c7710e3a191c4a783c300123c5c6ff8f390fe618544a086711dba24b491788631d76380471781e329e2397a717cf390fe61eb44038c9e9c034e942144dff92fe3c5c3b88dff0c2a1c7432380090fe625040f18671125a48bc4318e011cd537fe00486470e3a4864496922f10c618544a0893305c637fc9748ec702b63a6a700ca891c0137fe0048f5d1d8e3ba4544938d1cd637fc01980869c0328bc759494180ce2502640cedf0f5a0cb419882dd03960b346404dff80b601940308e931c8e2a247454d3f902e204c1259684958b398cc558e509513010c20e92288ee31dc44a78009102e204c7a88f5d1e2e18545628f57151234fc77e872d0e2e1c4411886592e5e3ba269fcac51eae204c8c48615001234fc9cc8e89089254ac45d91a9245e24bc43192711d8e37fc70096471dd138060e793191cd537fe40b8815002a010c9278e6b1bfb073c7744d3f805600dc0cb8ac9842a3a22562c6150012205c40888132a3a18bcc5586df2df63a2477e843d03ea00dc1d388bb117e1c6443594e71d364e3438b8ee904625f323b8c97f0ee21c9c38f8ac31df91dc64a7897f1e8e00243b88a891bfe333c20e96668ee3253c3d68771100123c67b08f1726a23ac23b8c7ed0786253c3b885ef12fe3d1c3d686eb0cc2191c004881710221db49f48f171d62185401d8671125e24b48d4922f074e218c21e8ec70dbe01dc7ab84491d1236f4b3388f11cd52ae60f18e62945f010c20e934492ff253c7a84771929e205c40a817915721dc43069259158a3d44323838f0012204c5448a2f0c2225fa544c7ad310d28be9f4894f07862a245178ac9315634fa544c01515112b160bc8815102e183400a92590c8e253c1e1838f0012204c6fe8f512ee625fc5628a891593398cc558a2e958b204c004838f0c8e253c6fe9773159225fe38f897f158a151c5454ac98786253c6fe807f145e2b0ec558f56945f204cb368a25145e1c9c376980a951310740474771929e18bc3b88f570e3e3d423b8c94f0c6637f4317860f0c8e00243b88f490ce224b4917886325d23afc0ad8e968ee3253c55c86331bfa) (q (ReplayFast.packedGroup 6 0x3cec3178a23267e10f401983a6813324bc8d48615072e002440b83330af6205419385750ade20440bc80990cb648e4a318633031a08ac7aa95411cc64ad479d84d30806250204cc92d0e32050c1cb8333102a0c9c2ba832d0af205e49e0865f234e01ecc219463031e47248df822b0132100c095853482870ccc196825b00123ba411a847518da101c73540e1902e2044c06406580ca318450486ab1089019635686b914322112001c0031015001e40b864d10261c42001cf1700ca050c6418009102e20544098179000e0384314864d24b2183400a93a707421c4419983270e3a1d0c1158f5708863bf40018e9b271a3b1444d8e6a8743205c408873b0dbd038678b80e1088611141d08f492a3a39fa1d0cf1701c2111448e83a11e2e0384221806503be3bd21d0c0071e2e038422180650286320c40b88130f72325c7a481cd1dc103860038f170286320c1e1800901c2288c2528f4911c60e84779872f1bee1ebc21348e394463d2440988e3049e1c5a471cd3f1dbe186c00488131d2a46249989399118e39fc8d48770894b03840a18c83078600244718df7084e010cb5e814301c2320c4718007094a204c8c48e05273211e45128e6c91c703840a18c8314461cac7ab44a581c2001c64f83a1902e0ccc19688130e221c5c32c825881c3001c78b8143190600241d0894f2a3a1ee473f8a2f193e39b2001c61b00c211e425292c911ca238c0018939235248bc43692cf01c2178c13386bc993f01949c68c9f1daa07843d78e4e993f01940e781c90f5e39424a7c3a1000e3c5c03281431906002440b88130eb2325c7a88a2f129e38f40e68e72929f3a3473681cf129e391a517c615078611e43548df5118e109c8d4952b074600ec2698eb11d120544b4343a18e3a050c1d087591ea228964098817000e325c78b8009242e289445d922f145d325e1258a898cb21c6a517c7ed001220544098ee9110e1414a179886944b18fc30a95088743050c64187b90c5e001c1d08ee91dfa071403243a1902a4e34a798a9108f23a6a003cf5d02863c5c64184770742001c5178a231e921c94702814319063c5c1e183a108ee001c0048a2f14463d243928df9084e1114740894f144a01b444d4a23902e2044bc740078286320c78b83a108ee019440b8815102205e438e8a232a3a18bc37387b903ea001c5449463192e2a42544cf1708ee54740a18c830f72205c408862f0dce07d400380650bfa2a2464bc445192d2a2678b84772a3a050c6418817102218bc37381f5000e185403283c3001237d42138c9f074e46a45444007800e39fa64fc7b92a3a00dc6558c9783be39d2544c4770c86002446383cb00aa4e4a511c14319063c5c1d0874e874b111454843a188ee205c40a81790c520e943068a91088611141d043a58c5211dc0048817102a20443298a230dbe28bc7709257118e28948d493991d0200dc22283a51bea0e9c34084d30c3a1e847aa4a2586660cb412d8a24945f110c3908e04944b3b8477a8729046a353a511c6530c52002440b8333102a0cb40bc871d0cfe25fc2218445123a3b8474093991dea096c11a8d3a92ff38146fa8a910cfe1832478c44709491ee640b88110c5e085c37347af80d24e4a354c06108f2491a032c0651e2d05160a28a2519ca333a0a2c6890cfe28a430640658286320c1c78009102e2054408881302f2019401d81450c361ee4314880b0886324c6588a1b143232cc1d3860d117618e4340864d0c9e19fc6578cad0e421aa47ad87af10891ee60a28065007603e40a18c83001215bc40885790f7218cc28088f10c7e25fc79a84d7198a329c357928292ff4db48cb897e91e33cbc7a6844309ae329a3dcc1450c36019401d814319060e3c0048817102a2044409817911e2288c79784431962286c50c8cb3074e32b4354860d11761c8431c87191e96211492786551dbe3d3c3dc92aa944723c40a281431906202c221872b195923c60a286a700ca00ec0a180090e3a3d4447893990eb123c630d863f0cea24bc8d4936d0ee239ea0a2c1431e6e050c641800902f205144788633045e1fb45118817102a204479d8f390dbe19f43448a170c19288e2bd85750ade15e497a8a1f9e76547473e48f180ca03e40a296a502860f0c00488f10cc6108c64b84d71e7d23c603280f9028a5a940a18c830786002464f8dfb09ae325c50f8425084632ac478414580ca050c6418009028a288c5448c9f1bf6187426b8c97143e32ac7a488f1145d32ae40b8815102205e4a8e862f1cfe183433f86de993f03e4193856f014e11140ac8ca702022faa544c1431906051451180650c7e2a24222928b194e1cc439284d71df23d646e18f54951301940a28a231bf6135c5814a23902a204431987a10fda1ff47a892f5074324747ab414580ca03e40a18c83001215bc2bc85010c66051451183a11512324c2a68cae9513002451183a1193612445444c9b9956327c2a58c9a995715342a48cca951332ec2a68c94944714fc29e8c931936124464a43a18fda002440983a114462a2464c85491992124465b4a8990261ec46518549199a124465f4a2399661ec465443a18c66002440b88110742547436f86e70e3a07d410b8a231e9e3a1c9b793851eb5288e40a881325d662dc3f08ef31dbe19549078f4a8743204c7a492eb2281051626988171022) (ReplayFast.packedGroup 6 0x469c32f93c100ca11147408049042a064c8df85230a424eca070c0030132019478584451d020f64c628f490c2a0004019848d190600240e78059278e257474b8e3d1de9000e03283d9318a0e5c0008099091a320c004881502f2547431787b914460384a3198430cae000c2228e7f1d0639d473986152a5d000e0bc83d90c5e610c04c848d19061ee4c62800100060024784822f31463bac76b87f300b22522032c3d9013212346418333065a05e40328f0b045e18bc3dc86eb30863bac002825b1dae08d4637406587b263141cb8001013212346418009102a05e401980651e9218bc3dc8a2301c2518cc218ef30c72195c76f8f4b046a0e82032c001006601fc1ec98c501321234032842d190600244098615244e22ec8d48719125e050c65983a31446101c38e909e874718540a183d9000200241d18ee10c820164987930505921eccc4f91408747050c1ec8001001205e4c2186331eaa54fc8a09297314d050e0f1800080cb0f64c628001013212346418009192600143dc8f49039e47247704005800a0f64c62800102f23bcc77a81cf0c5e610c76a400587b263141cb800101321234641881502f207840e38f491dbe288c070865f28c500060018001318a3caa000c3d9013212346418179000201940028e631caa547431787b91446101c72298431ca21c7431d83a31c9d00160a1822f000a3cec203c397013212346418817102a05e4a8e862f0f72288cc21860d0e3a18e432b8e831dee3b8c1d1c1c9251508be1cb8817102a05e47858f0d0c5e195c3064143813212346418003001205e439281431e1618bc3dc80e13086628c77581f51dae1fcc0e482352491050e31d80990e4a002430a8005028619c449791a9242e15ec2ba856f0af2287a0a1c7ed045e0e5c40b857b0aea15bc0bc8f3b1e7e18bc3f792391e81001603780430009019600083970132123464188170666205419681791e923c24a8e862f0f7239fcc21860d1de6111476f86571e96096c11a81c518dd00060d38000800b102c047400182861a9c1cb8099091a320c0048817102a05e47308e651caa18443958657071a110c30686331cce1fd42038e4508ea4d74497892d235225344aa936d074600140008e5f0d76179c2528e4f0bc6394410a927705521df40e680648bc707248b0823130ed129632b91a700f60b248df85050a421efc73444759cc21904727807b230259b43ac8cac880f110c3958611242e22fc8d4893b125e19c42f186410d7a393c0fd807b230239420a1c09900121c840d38e611caa18ec2038e5108ea39149459217117e239c0a18e47039a393c12493c082871c840a144758132395422186eb091a320c0048333065a4e6471e85ef0c66391c733847b1bea397c23a91bf00f6393c13194ec88eb14842a38e690fde381a203c099034e395422187210dd61a9c2468c8304ca1d4cb368cac834f01bc9c9414388f623c204cc3d9318e3cdc04c80031e56050c735409981320f620abc1cf00b2458204cc1571e6e02643088f470806069c201866300120cb419881e3080e4754c6182db1d823b8c63e82cf1d79101e32f865b1dc662947ad41579e6e0264308866300121a5c31d8157080e11d43228eeb1ca259b41c684a502763ad477888130806148c6518a1325de326449187b71df5191679b815708ea101c31d80990e3e184400488111cd612948d487011016100c0f18ca10c8a00cc3b8952b0d722b2462f46458cd21912405c0990c22000c004817903c619d4496871910163c3c319984331463a7476b480b801200cca958f3f0c66218a380cf471e6e02640ab84750c76101c73584a523521a5c30880091022100c3fa81e30c8a32845098a152ada36fa252c63b0e3e1844004892f03c619d223ac4070132000c7808eed1cb200cc31d871f0c220024193833103c6486449791a90ee254ac73c843d042a0344b949276880f000c0a18f2a82af3cdc1ec81431e6e0f6431d80990e3e184400481571caa078433a892d0e32101cc608ed6880f08d423a415780120994331966d25fa24b449f8f3707b218ec04c871f0d2e0ccc19684071016055c38084a50806397a405c231046a4f04727440780124bf4498889f125e46a479b80990e3e20444098033080e54aa252c6eb0dfa472412d8c6c880f2c3458786b916021bf413d43d980063caa04cc00301323caa1d4c85f18f102660048817102a05e41cb98c501323c247a4951d0c5e62ac73f98430c1a3bcc01b8edf0c72195c7a582350742050c73043a1838e01649268c7881330e5c40b881502f2026432b860d0c5e3d5a0d3d1c9315d0266561817901320e84c21862f2392101c0d343a187423b540e7814315890e860e481e11c9e050e20397d88133050c04c8efd0012205c40883a11ea65bec07084ad15f90e8600492fd125e46a41d083a9006600dc73195411d010ea61d0861500120ea41ec81970bde3cec20191d5314e224a1ecc009064e15bc02680491e763a9c0ac840302022fa21d0c00928fe0384015952c8287000c0048333065a05e47858f0d1dd618bcc2198a31dae096c3f98235129231b402c84071ca90266004817901323bf48fe862f3086256204ccefd125a1c641cb88170af615d42b7817901323d4c317984324723b8c7ad927f1d820f6479e4099925e46a430a80090e4e026464e8403080e))))) (q (q (q (ReplayFast.packedGroup 6 0x3bcca8e864d1cea3bdcb3593ce813300240009833000a050c02d83c30006123431c939b1026051432686551e923b7c7a7951d038e026404383a112e221741188719245e1c5c95588870daa1ef48ef93e7305633520a2c14503ba055a0a2c003000260cc31a939b0012205c40a8179038e483c7a98f4b2a3a193c1178f5b005a25c40a291df0daa32720a1c333065a39447278e610c9a096c7328477046a34ec33f8d4e800b002400281431ca2393c73281c9241d050e33183c3000260cc33080030012204c02d814302ae0b8c043802d045e54744808ef485c7217464798b0845f39d49078e8282af000c7708ee32a3a4f3c73940058cc6000c000983300121954002805b0286055c7708ee72a3a026404382e312661fcc2ef41578002198c0a1805b30661954001822f1dfa00240ab8c78845f198c00480992a3a259c8a0415780024e6c0fa800910ba21841718719113e24cc955827d05e6177a04cc009005a055a002c001306619540048e4f1cd2019c4b34003800639ac000939b0d4e0ccc1938005045615d419687af2c0d019620c8090800b000c2468001306618d40048817102a05e43328c87124e001420c98c50c9a39647228e65088e1c8423b897e800b0004246892727ce19942ba856f000a15242ee400580024e7c246892727ce199400183d9000a1e5c4044005800212344938c8707520014c19822f0132195403285cf1c690f6620b8e6a875300049cf8c87091a249c9f3958f0cca4e6c14283a90a9205ba1d4c48d00021a9cc1983a90caa1d3a1d4c001091a249c9f38c87273e15ec2ba856f0af247cc0328ba5088e39f2032d8871ea10016000848d0cca000c1fe84011cbd000e353848d000260cc9cf8635072a002440b857b0aea0cb42b7833102f201fc00180050e3a01943328c87124e19fc9f3842b308648e416e91f302ae111c0c9cba516c60bdc57f41579cfe39ccc188e8680cb1234000983300ca631432b875280cb0004c19800900ca1934329867f17162bf407084771dda071c76c40e19dee071c771406580024e6c19983270456029c03f848d30660024408881308561d4c8ef87092b0a050c5f48c9518da3284651859306920534b559428800b000c03f848d00024e6c0fa9833000a03844a58157032610ac03241938c9a194c79e8edd1de201640e3949682af1cbc3908ef30c9a3bda070c00300fe123400098330cca055c39081930856195c07041938c9a3cf20abc003000212344938c870cca0014c198635072a05e40ab98c50c9a02620abc07f102e15ec2ba856f0856610c91c8c811e9d019600080090cca59b464e40058e56198c0008005190e050c58440058ade15ec03f848d0cc61cac35384712cce064a001c48d000260cc002841500ca19640018157190e249c1178193074737f47a8422f8e563d420c9ccad088e3a220abc1570e56000400284150286000c58441578002000cc1980650cb2001420a8ef31dbe1cbc0e38b08828701fcb3640038002001420a86a7091a000c2a493e7124e1d62001c001000a1a9c24680030a9a4f9c493921a80070004002800325f2000400284150d4e12349cd939f27ce050c643875882870ccc193822b2b1e0a140b74065800200141fe84150d4e12340328c87124e03843a7809881c31cac3908f4a81333a2404c84471c0902667ae84771e5501960008005091a105403f86a70ea60194397966d161101960008005082a0ff403f8eed1dee3bcc02d86112cda4a4a002c6a7091a00049cf857b064e0cc48ef93e12d62613a001c001000615ec353848d000a4f8419384ed273e0cc4b5882c0800b00049cd80030af615bc353848d08e20324060892730664e7c31a8051072a20542ba88110af205e41fe83ad0a8e1e8400280e100ca197404c406586660c9c196833104b6039c00c811705810016000800307fa10549cd857b0ade1a9c24684710182249cc198051072a15d42bc8179000a0194070c6550133533429d40658aea0cb4330852502c9001600098330c6a0e5440b8333102a15d41968579249e197412f853b00ee47a409581b28007477c29f93e680030f6400191a700f6197cc62800100fe0264246832d066247248df842d0a46537a001c00307b26314000809900120014032872b0c2203847758ed700b2055c4ae823130ee3c32070c0990006002400083d9318a0014032872b317e46a4497950b1daa07844ac40659e123bcc76f80330c36110c1d483a6800b0f64c628f510006000404c848d1906002440b88130e5618440028ed70c82073c02c950b02ae24b41188719260a01942238e77273238f42f78e8f27ba1c6c786406585920f64c62800100fe02642468c830012204c6498cb3085a627c3338f11195e1ef42a38ca8800b0024000800301321cacc5f91a9125e542c774400387b263141cb80010012205c40a817900063c2c7a4803300ca3d4c32b860d0c663d540028ee10c82073c02c808705c624cc9a94005800605e440a881707b20e5c0328f530cae18343198f5500023c2c01998c51e92002403d9181271a001474b8057010e0b8c499953f2a6d01960018f0b07b263147a48615071a026424680091022204c0bc86eb0e4a18ec0708ee1308618cc7aa8f3b00ca00143a99219193a334c668892f237632e429f867680cb000c785809907b203847708f3b00f6) (ReplayFast.packedGroup 6 0x25c63578f5692cf20442ea495d87b2274a4acc8e31355255654683d913cd253e4a78a990d7229224a7c6af0d6228ea171c2e321792536860908503fa40124a4c371248124e60fe894891c7238c49c494b87ca42ea4a4c4491475250698384da927f16f42be4939872a0e5c6af4931938e274c358898e8bab0e641cd85d4924f03844ef491d82020e641ca944302920d1405391a114a1240624c89ee91e3165ca6148e58d2e46921ecc5df0efa0f641cb83990736239442e85d30bae0f8c795857c91cb3d1c1cb8399072a0e6c62c85d58bb217542be43d9872e0e541ec848d18b20e542e985d71e2e45ba3dcc3f31f691df62ef83e1003a005404787b90bbe1df47e1839711ca0f8c7dd48e5872a3eca3bec7b90bbe0e5c1ca88e50efa24542e683f107d643823bec5df072a21dc8aa877d2a8a541c05386a708de021450d48e58bbe0214510477d872a19a43be90e88bc7178cb3e48e387c222a23dcc7b91385224ec2695608f73224c246839511c6173448a887722aa1ee2471c5df07c212ca454c01d002a022a44fc9150b9905de454959282eb05d40bb884a912712344e1888b8f5e1732441c2812751218e1a5973e90bf09c43cc48458b26112ca8345df8bbe270c23ac475108a21762ed85d30bae3cdc8b7484588ea21142ec9116908b3d1c405c5bb22dd1c061cb801d002a0e54258808908491aee1a58645853650e22efc4750b9a1c0432286bb072a245443b91550bbe1ee6b3e95451242541c07c80a70eda1a9cb9089b88e031aec38089150efb21dc8aa95450892541a380c4750b99191623a85cd0d7626ac1ca89150bbe2a543228a9b061a286a35dc6bb08ea0f644d58593072a1df43dc8645122a1c044e147b98f7226e2380c7010b951ee63be86bb08ea0f644d5859313861c042e587afb0a624523bec4750b2616a43be85cb122a21dcaab83950b5211d42c9877d0b9624544d586bb0c8a26e23bec47507b2270a380c397073616ac2d685af15461c0455646458a9a1912380c54729fd1aee23a87010d751dc68ce95068e030e5423a83d9138626ac380841b0b9a43d448a915512421fd44e64701872a43ca1ecc6bb0bb20f6235dc39521d1199607c967c8bcf12ac35d4475935611d42c983490e02179c33285470a9e153455b8771155d199633289b90e02179c2a489c28ccb1c042f386650692164ca0d8abb0ee312fca2181010ea721e447c84da8ccb150c29f8abd28362aba2f3c7010b26179c21e84910cd2245433b85470a7e1994a0d8aa08bcf1c042c987b9122a1ebc33b85470ee111d64d587010bce12343a9877d08ea164c3d789150f7312341ca88772a8a029c8aa95070d4e11bc4d747af8b9219dc2d6853f15411df6380848d0a921aec54a4475955e2a5c2ce84748ea7179c4d587010b26177c48a87530ee2151c33b89c28ee31d4c2c9941b157a17242d68aa68cef19dc2e447538e0212342a786bb28362a6a380c48d0d7b0e541cb8425003a005404446bb8b2e11d233bc5ad0b562a8a334c3490ccf21dc8aa96332a89199654d8491154d191643b91552b0e59f22f3c4450886584a2f1d1872a0d177e43b91552cfa135c49045cf8eda03e4b0244a5902616e48b7447587320e54a61846d0d4e101e053961287b30e5478b85d522dd0eae25695b88753135c1d543a18caa1cfc95942e3a19e1424829427d883e1d34349422f807618840e893bb0755072634c869d04bd055e2f785f90dc5051602d80311105050e0bd860d24b200549d040e1868e1ac42c2881e816f011445b409989f6512427e40098f9a14c2001c915229100067a38001273e0c9c1988003081e47fa001cf370002000c7a38417012100161e885308007001400098330c6a0e5440b857b0aea0cb42b7833102f202640018e59318a610c91c86571cc2393c16e8e69059a31aa001c005000260cc001865f1e55000e04c800500024e6c0fa98330006252c78f8eed1db219340ee80591b063c8a001c099000a000c00098330c720024331966d016e54740708e791dda3b640168731074201644b382351e4e195479140e180060004c19939b03ea18d402883950012205c2bd8575065a15bc19881792472195c16e8e3901c23b5477387f32a5224c444f97c504f9038602c89671df6222c7ad40b780024e6c0fa98331e423bd477086571d5201644458f5281330014001848d00021994a908f2107fa3cea002c003091a0004c1983c3000a199464389272a424f9c7318e8101323d4c9e78ab903963d243298ee08133398c19683310c9a196432a8f4930563b8416e914103c65fca002c3c3091a0004c198635072a205c40a80050ca6493c7358099085659b4000939b091a477c9c78009016e38e464e40999cd6016c0009833000a197440b8395102a18d49278653000618e4004966d016e02647a98f5b2a3a1fcc7418eab005a538204cc0b71c721234000800908ee0264a7b8cb927d213b473795a70ea502de0018f491e9654749e78e7e8133016c00193cf2526184c6fd4005800260cc31a80050132394492287291cc219347324099800a1c7400180013066002477e87310e5202647a58f531dc60384327951d045e3d6c01680b712e2126479e841519364f8204cc001306618e400488130c9a3d2476f951d1cfe00b494283a0800b000c0009833001200140a180991dea)) (q (ReplayFast.packedGroup 6 0x59c305968b08ea180c2fa86070cee523c47886e28cef253cb4589c30cee11d43058167094a181c1a883750c0617d4b6e93fd0dc65a242a98525096e419409c9038929f5a2c23a860b02ce129430386a706a220ac4e19725072a173448a8877129e28ec25b8a60929f1b7cab089ae8dbf27f435989ea8c0f17d430389cd138619dc3d084d7140224c430185f50dc244fc3ba89d289c3253c5638a510d662a72252c6df2d16204c23a84e1094923c623a85db134112960b3860b2d16180c2fa86e12e4a23c451789c30b2a1292478c399072a622a42ec01507320e5401180cb08e51b7e2e0968a8c172174305968b11e2204c537460b8c165a2c42e88f1138619dc30185fd0bea0e5c00e8015072a1c5412590ad0d1a022454b911b084e3f0c0e78a168c175a2c42e89e10c16180c2fe85f52dbe1b7c38a968b0b820d64409839b02aa45da42ec98508ea2174b4586030bfa1c544ae8023002a03340b781e906fe180c2fa834d04fe08ac64386de92bb4cac4ae49cd8bae2fa239ac7350b9926fe2fe86070fc20e544eb89af137e27343d88d2894bf00041134a2f945e297a54bc397072a43a487f83e5223513861cc83950736138c2708a9699030f844548a2d945a5fc254ad4b32ac127de1a281fb029911d654a8475138627dc640968b0cee2fa42fa86070b4616743d09855226932061ec89d313ee168c5f4968a98df0d14a3849f788ea12dc4fb4a958c0617f454a871098c30004199832704fe089a54ac475102627dc537c4b70b8231aa4fbc47513862a6c88b49ef893217324f0c399072a1694064846c929309fc4a449a18c0617d41cc83952e4a11b423789018b461b82466c64b00ce233233bc5df0b820e045f4857f0cee560c6e294a10f5a2404bd185a3138e31844df85ab0b8e244c47e89e1024a26824f0d563137124062ef838117d215fc33b95830b824834a508027003a5ea46e287ad02ce059406b895d0dd627f44fb89e1120216ac09285c712265ae44f74677934e29bc5f4857f191e19dc48a91552faa204c2e08c6b14d226bc4e98a9528f5318624f89ae94f70cf4a3d4a15942a451a537d5830bbe29ec1788a6e97130cf49094acd8b0e320a559c5df1537271c24c89b4952b0cec19e8337130a274cb13899a94e312dc88b4a6587b227f252ad87d093e2e22514c397072a28a487283e5149b0fb47d54a29872e0e5486d87b921f5287e1cc83950e821cecbf645df9902182c64996df192631842ef8c9318de28a454d8a9d17d2168454a954712da236c50f4a2998de177c6498be90b4226d42d684910b96245448f915510b628a44dc954713a528a64098acd156651b4a2e8a4d14ca0bc4538916314aa1e641368a2899375f8448a4c99a65652d264bc35b2355325624885ca992761b42ef4a0194020f645664c8f87025282640c027003a008c2e0954f07025ea4bb84c6f8b0a160c54e45df8bbe269c63789d302ce008c00a96d3019a26bc4c2835106ea204c6408375190f0d441c54c838b8e467ca674c81931226d430185fd0bea0e5c00e801500460a141418197131e039c4c981b703e602c419a8c81033e268414d899b030642347fa8fe10e8a12047fc4c819ffe3f8c80084810e8a400a637c5c30efa31ba63cc3d9130931be0b3898498d716948b745df8bbe31aa636c375069a0a141c54c6b98be2614630c5a517d1177e62f89a72da626d424a85df13a5317e4d7849113693166249843128152fa640996a095a31b44a374ac98b1a5e0a562c35b0da6209a561c35b2865259e2d18966957b5d1447d84dc95771eb49e44ab9892651aa55bc59f0da6521a55ac6d32ac92abe1ae8158954f065c1614aa586965152551c5a32dc52a863c88a9f86ae0b0254cc39507361e7454bc59f0a0129a640885a722dd29868748449201d297e4f58a050c0617d400a83950046034c37389df28da1ae44b690f7202e236c22285cc94b30a6c1b782da945f0f6454e86030bea00541ca802301a61b9c52880b12ac2402480b88770886227a512c6890eb1288eab08a21a33e17324f3c9e7150a02c451b4a1f8b9216b45484a1982022a5250ac3d902022ad24f9c36d28890ac6158916e89af2ad41ec89f285630e5478b8001064e0cc401380150562134c26b8eb1057e046a509c3672a990ac67a38001064e0cc41588a1300020c9c19882bf142a287c29f8a1914b1287e4098a6914ca17f430387e11b3e298250ac001055a3b4a509c0011da6284c2a68a1514320ab452c4a19872e3cac1ca801d002a022cc494a1580020c9c19882be94270004193833105630ac415f8a5e856300047698027002a0aa4158811b1d6128261cc839b1ec215f24bfc74501a925661bd964a8e030404c37447592b21c0423a496787320e54a4f480b8b322044405447588ea259c23a859926cd25c62cc85d58b72177223ac5d511e2238c4e98475130923c62cd84a48bcf09fc8cc45d591e2179c47185d50c0617f43888971153a2aac5688493241525c623a8169130923c64718a088bcf238c2ea88f10bea180c37083950b2e0e6423680c912aa26142f389d28bab180c2fe87110bea25c436f84ab15162a1c54786ed1eba17524b8c5d50c0617f4388897109562a2c5439899151d25c64bf8a91154a25c4555497f8c0617f4388897f14132b1c23a816913f925fec4c8ad1153e) (q (ReplayFast.packedGroup 6 0x7647c64027a0fe07440df96a68047505c00ed2032421005600a801d02d6270c1cc8395143611b4237921f011a15fc2d285a30d4e177c01384d70b92245443b9155004624745024015803a00540b389a0811b0e641ca846d0c0e11ba01ec3452885009e2d789e48047207ca83834713bd005601389ab02d6270c2ef801d2da600541cc83950046032c236846f0b3a1a9c4eb89d3130a26d44dc85af2a0e12548ce9210804f007401e8c6b0b520e641ca97ed0d4e5b4c0b589c3131e28644e9401d82d6270c069981901a60e5c00e8015072a075401390fd21ce02347e083e71355009e01386030bea546cbac86e6819f0744846402781a6180c2fa8027003a005401181f70dc6046414181672a2a033c0469327211a28a450b89e7101507de0ea80d3072e0e5487e90e714be44620eac0d307b21a9c0fb874f13fa07520fbc6a707b207dc3aa975909c107de06985fd0bea1a3c35380d30bfa17d400a80230d22033c0fb8167304e1ff43be41f7802a17d40cb908d003a034c04682b10949075651b8a850d662a2a069c5f5002a075406981972119034e30185f503ee1b8c0ea80d303ee07541cd40d3802a0e54011946f223a034c5308a0d201d0e6e30185f50dc6138488e41f7872e007400a839503ee022421341f782ce00540ea86030bea065c846839b2a36005401180d3201e07dc865439b83aa00542fa8197211a0f841ec8397003a008c3aa828323f2039c35e842121fe447c856902112560ac614191f903c33f0c0e090ac83ab05ac62f89c282330f643ab403d8c0617d4408803d03aa1b9c79d816b1386046449c81d59456046640881190c0617d4370856f10ba05ac25b8119803a008c0f080e7007a238c4d583d903aa00f440886030bea0eac373811883c30e5c1ec803d11c607845438e9b145e3caa0f0c3d903aa00f440886030bea0eac37398b91d363d747ab848113d507561ec81e103aa107c00083971d3639ac7698f2b1eba12040eb8a1c83c315bc40886030bea07843708f5710ba13820f0c1d5007a15d44098397073612b43a38689147e056c29989be83ab123401e88e3000220444098a37151a2a3c0ea874d0e8e3b4c7ab81f91df907560b589c30b5e4134545403d8aea15bc2fe83a5007a106c528868b056100f651a83a51022180c2fa8397072a00f437084ad1152059c5168954807b24c451a843d074a15bc1cb8399072a11cc0ea8c81087a00041ec8395007a3c347758ecb1e121c7c0fc8a49095a28da01ec00107b20e5c0f0803d1e463b34776871f0c7623c20f0c61b00023d2c7678ef30e464f540fc88e4807b186c00083d9003a18fc0f08ec91dee00f438f93bd03b636f472841e18c36000439688f10e4e4ef40f08dbd1c991c9e000803300763934bc98e9e83ab00041ec8397072a3bd47908f531da23c2c7a4872703aa190c01e862107ca4ef2498c3a510220e5c1ca89311476290c7908f0b1e92297e1f289aa9487180c2fa874b0dc128ee1d28a350ade204430185f5095a1b8442ec16710b924c61d28a35102228ec2568930947722a41ca8397145a26aa51aca35003a008c51d8a43074a28ec1ec8603102217d4373875114a30c9c196874d0715290e14180e6947f005401180ce9477180c40885f50dce13847ab4a35b1723a6c2ba83a5091a15bc408881302d6270c51a8aad155628fc2d785850b8a24548aa985b0eda0ac251ac3d9145f12047ae4a2b872a15bc1cc8a2a874b15bc1ca8399074a28ae2368a1b82ce5c9250cc585068e2826429881e874b0f641cb881102d6270c30185f5002a0e5401186e7019e24e47908f531e163cc47408477074924e600a8023019e0004408839513d628248468f03127239ea506c1fd1475282624889ae93d72aac54886b9147d253e1998a5e88eb0fa41fa8fa887b311d44e1816907b10ac61588a08901740040e1900c894b286c51586b914190f6623a89c3130a0f6440589d288eb129423a86eb13d628644d7894f134d1df647189e7201511d63be84a508ea059c50f9765145d287e1a6973e9433129462f4a1582360562500d88f057927f64548a2893d711d42ef89d693cb16b455649e186964e1a4e6c5bf026214ea4b3c1f91ff5253e2c1966e924f0dac90249019442533a3bec4750bbe180c2fe871a894b129421e84750e3a0e5c1cc83951202287c2d2877d2fda11b439f90e921fe432c88d8a970c7e23c4a8e908c8efb2404252816708ea1cf4a3785df0dd6274c4eb85850efa4812480c47519321b7a33bcfb30cee3eea478c615007a07549de44a588ea0e641ca848d12ce1294bf686df98f2274a252c48d08ea259c35386d5094a26140b388f113a6161436f881e91e311d4252898502ce177c4b1915313ae1bac2d788350efb0d9c4d346df867a0d1c51a44a588ea12344b385c30efa274a23ac47513865a2c55984a48c17182c3fa87f12279182e8a287f32275129647884a50c165a2c40986eb0b8211d44e186df18d629a427084b722391b7e2e6891522aa21dc5f486df0b3a168c4808a05142a2a02480ca6507b2249a36fcbe9145e167c36f4475ad16273423a46df8b9a245443b894f12021b7cab08a19228d24064ef8a430202451a36fc9fd0dbe24024a7c9e5146a558453a490184ee1cd2478d68b0c16181c5f4467787ca3f4a303c6030bea240437144a5894a) (ReplayFast.packedGroup 6 0x47c41e4a498b56279a521c4cd025214d251fc01f0032277a51dc7d90fa6183251bd649002248a251ac33d289e0e12429c5af0b02214ca2e460383d209648bb8603044928be35397228f4b21dc8aa915e89f313f43d284f8945b16f441c4a2b90ee4554b3e9167103928a61ab8828943b16e42cc883d023e20fa110c58d020a2af2107c20f04420cd250dc5b90e2d28664148569107a45e44aa4a1780660fc402c94e4941b17e414d85fb0bde24ba504c2c327365c82502c35b29f65eac8d586c70c19047e32a91ab0d32047a500c7cb2aa927f603a91d093d71a6432b860c8bbf153c2ef49e78b021722166d137059a42ca4f2c33110220c9c00082bd0f511f863f393650fc1012e02595a7078218c4416409d8d36027421d4015802a52c24efc0152fdd275e00a95b293a70054bfa49c7802a58524e1c0152f8d26fe00a95d493730054be549b5802a57e23c1c0150f0526be00a96f0935700549c549a7802a5bda4d0c0152b191e4e00a879293370054af14993802a57424c7c01526f5262600a95e6930b005495d4969802a588a4aec0152b15255600a92c692730054a794931802a518a497c0152ae51c1600a8704925b0054ab4491d802a5332478c01529a5239600a94be91c70054a6c48c9802a52f2448c0152385220600a925c90bb00549274787802a1e1a08fc015023d183600a860c80530054014480ba39e17e421d46a98b7a1f2441c44a787d2129c35440398c2e478401c47f589de4e023f8c5850b5e55342e4830f2ff91c9e2c285af1411011e023926e8e3f205c4098a888dcf162c4b445e9808a0eea16cc6532c7d0b3e6988d3d1a750ab632787e0855701149144031812239ac16c871f0e4e3d4415680311e564bbc471403180023b4c30b81d700620fb4938892f1e8e477415542ad80023b4c3938f510c2e0b6438f8891012239ac0eb8f630c7a0ab48e48f2b07da49c409d813d125a3b1c758922f01da4c5ca7a42ad8e4e3d8c15688011ea2000476980911cd6075c7748e9d0dce22341f991dd1e2e00e49488eb0855b1c9c7a882d90e3e024473580011da60b3c79585e9055a3d1a2f4c71f00023b4c73581d70bd23ba2167c61703ae00c41f692711b4e0bac9ca42ad82f60ab43938f5105b21c7c0488e6b0cbe610cc2386311d8e3c5c16783f31b4d0ab616c871f00023b4c0488e6b03ae0c9c1988f61057e0ab463d47279e8e0b643938f630ff61df2393c2d91122000476980911cd6075c01887270ffa3d849e988810e323a74774865303711c9e00a885d05b21c7c0488001102e2054193833110160afc6bf8d6714c60b341678ee91d8e194cc23860d1e56189cc49471f8fda1c7c3be8f630fe23d844058f468e3f1fb40008815064e204440983311ea21fd4c438f471ec21f8c34a85ef0e4d0b66464871f002a23240bd8817102a0b647a8865311ca183216cc0911cd60b6447142ab8556061a16cc63f00023b4c30b80911cd60fb446481d700620b64c439271027a24bc4968f471d62477491793d3030e53d47b082a90a0a13c42a881690125232616480011da6024473581d700620cb440983311dd20b7416d92ef1e564aac44691dd27a63d847a382ab0a4a061c97586171ea122460008ed3012239ac0eb8031065a204c1988891059223244788ee905b604cc03c8f2b255622348ee93d31ec23d1c97582ab2e623d42478c575065a01ccaf548e580023b4c0488e6b03ae0c9c19886250c4e600c7b09893055a31d2464c32d06620b7403b82de91230244735889100ee238a448c8c91ec62244795989f1e8d22464648f631dd2000476980911cd6075c40b88130c9623944489401276e08c476380711d3608ecc3a8f5c91cb3ba432588c91ec6000476980911cd6075c0188815102623047a388e51ec24f4c440871928024edc76380710a4a3a6c3f5823b0caa3d72472c81110261fe434a92a10efa134c78b8e911ea12326774805500023b4c0488e6b03ae00c492d888d23ba4f4c7b088e500f23cac46486e691cb024473588e382763b1a464d89325423d1a454c815065a204c19882dd05b6193cc56480b8002205419388110662202a42ec0011da6205440882a9055a3d843fe973c90171894500973c8efb205440996608e4f49b427882bc85570004769881105520ab41558f611d621fe4a04471fa3923caa373c32d06621eb416e922c8dbf131429e84f88d7b056427d84fd009618c422c83bc829304040a4468b86ea5c0231dc32f064a0af208ec6930c9e0474347461b812e2322303c607060a0bf4648460798e60c2c63d4603802a18bca7945fd839e4f122fac7b128c1177e3448804802b00544d38307131113861b385af0b0a2e22252c6fd288911468cf955087b316e441c42b186f620fa00ac3d9002a135c4eb401582d6270c27089af0b06129415889c7002a0f642d785cb1226454c46f94571326114406b89b50dda50da270c01502ce25744c244d78b824832252c2b102d62a6c4e143ab86de4f221d2c5af28ad0e6e1b6914287334074bd090d8872f0dc413f918c872b50c4a0b42b1802a07de14291b4802b059c4c2816b138607dc2c38015122a21dca67899b131e0d140a5944301f22a644dc401582d6270c00a848d0b9907de0b386de83ab0c3ca2041198eea616a069c0d3211207747c440d3b0f207447d1408d83c6)))) (q (q (ReplayFast.packedGroup 6 0x35d251ec585284a505a51dd5f50299287637e9204823f0dd41a885a3023d284685982d120d9283e0df81cb1f0928360eb907c940b0134ba749eb83d2098a2fbc8b511b622bc8a983670b5e16142fb8a4e92875ccc37684991285274e0df9090905b20b407f8103187120b660d81011af5004e009882c939f004c65d411f8026047a4c5c0131315264600989909393004c50849c380262a2a4dac01313d526be0098a3a9347004c50249a1802628724cec0131419005600980149337004cbae49878026274a4c2c013305125a600989c292bb004c4da478380261e0a4aac013135d24f60098c7a9187004c4614937802626823c9c0130f2524c6009899a925f004c4c2492d802625a2492c01312b92476009895491e3004c49848e5802624ba382c0130e09238e009892c9193004c48e4891802623c2428c01311c91e1e00988e28e33004c464460d802622420e9c01312490696009878682f7004c3064029802600a2031c063255905e649b893d0e3221440d29363245500860e98f988037071c7c64013802605ec01081f502f2261c00d8b8882fb16dc8df4179802605f40bc92dd0041070e84081c3216a07047e741c383b6070c7ca499786ae1e9a4a2c6b1093216144a24981837e42da1c4c5b70a8a554a184d7a90dfd05ee51e89a2822b056c16d40258b2a2a6a009c01302f6273a009ca3d0026268c0b38980802728f40a38013004a268c1c38389141e45e408a899701fe3ac20bfc4c50a7a14d20bdc17b070e268c1bc82f1133905ee0bd8a65134505ee547817b002605fc0bc838315562abc62f8357057e1e7491089c905b60c22669c37d072d26ae8d395a8905b0d444d546998b4620b216bc7570d321d62169c2d705a60cd2668c179005207bc44093ab036d333e15094888dc71804371431f83ce0c7a666c5ef077900e60ec8038918b0fac4624cc984522bca65fc7c505460b7a65dc59f0f1e5abc36586bf10521ffc191867d24be183265bc2e92e9132b6401803f101132ae140917699530d74c164a9b8a922a6a64fc3bd077e117622e845309be15f2564c011001a04d24f2cdc7299d1ee62d685ab196d023e2ce808e8beb20544f2420f8002083a0a4c58d02910ea62d785f4820b0414564403b80760ea230fc3ef0f71062630f8188993b0004b344c9980024f0a62fc35718bd1c862ca872099271cecbd94a978b3e2a5a648c0412631290e2df8a42947f004451f498986de47c236fc5950dbd253e1958988813b116c04e4327864e253a641c6c92b1132060008e4c863b000476941a182e6068218bc317063931ee32e95c4925f0ddc49749a786aa5ca2461c377134d188631088c298f35f74ada4c7586526092639c21730352b1ec1993ea956b0d6cb0e498986662622508c5bd147620f24c8c5bd13170d441ba811f823e4832389c35d22ea1b7406495cf27d255aa302c375294117fe2c28b0c83f307a4bca401b931618142ff817b02fa05fc132801b14220d34c0a8ac7156a1b4c1cb87131322058413281f9205208cc85c4ab582ce2ad2563c17d02fe204c1ba8334956b273c132817d02f20d3411280a7302a1a9cb0989809423006c4d1899104da261a1cbc8112f21006e4c586050bfe05ec00d8397158e204c38881671569006e51e817b0026006c0bc8a11038a07440ee80891f0131ae1bf833498bf05fc0bc9474942f188450b4be986c616b490a4a9186b62a42563c371158d2e2e19d8dc0971305ec00d817911365a4255ed61b06ba05ba557c17f02f24b92556c5990bb929964088abc949f161451a4a4b86f25192523d591049e1bfa253c479094d291625f8220947b0c1c4c34a0f82fe05e415f85cf05790c261798309141d28c62dc95529417070c72749dba33a61924b3c5852c551e8e2d1976e8e4316dc29e85dc8c1316142e443998b5e20d21a7c4af0eb108de2928556846b169c557402186e600820fcc6eb073208dc11a901a811f12b4acd402180420c9c1c5402182fa05fc0108351066900860fc91790042023c1a78a468bef20d439085ca869f293c1a789db0b260d2c5188aad148a5d0448a91491479023e505834b149e17dc304808f0f46292c4b3408f8d12023a505c17b02f229924b3c34b14620d3c4ed81792c0a426407c8d7c804300848bc408f8026006c0474021869e2e2401081791416259c8038a0b82f207f40fd908a8043004c01080ca83f32e248bc834b03f2282c1808a3083f30d3c0098021130e2e2c06581f8971705ec0bc81fd03f62e2a0fcc17b02f22fa40fc81c51fe12fa60bd81791ffa3d9c0e08ff297132e248bc4b8b9f06072c83d4b89869e0d2c4c089cf132e164cb9d9506958f05f40bf834d06692af61b9835122f12ad61a6801302fa05e401082852a6a6052555caab132d2ace2ca854b0bb92ab64cb816b15570bf44d14a9d8956177254dc4b10bb92a6613c914e952f1e3cb5f4a9185022ad2547c81106ba45e2525ca4b14621ddc5274a8d8d7e2a3441f85690ae646ac19286a4951b0c8419591ab0ada1a92545c95d23f528b63ec8a2c9513124ca1b4a878ca24bfa542ca81172612645c54a81894212545d84a75a7a22c6c59286af1651104625b84b9082211ca537c25f12720962534c25f2e06266a532c0271415033600b800d0199298e14d926894bf0d94134917094a304f409d902a823f) (q (ReplayFast.packedGroup 6 0x3d124dec7972de926de4e085af002a161c1c98391101e05049c149a58d0a1d624cfc6cb304d260e3cb8aa492c346fc1ef80750dfd250615194fc91c32044b71943506ae1e442b585690d961afc50c891d06521dac41c870710a117aeb578541139e1b2c35f85e58f9a1f0c0bd45e18996578229cc70315191366ac884c50b82277437f448b8b7e23240b24313866607b40f5940c818b02fc0628028813b0f4c69d4015802a260c4e589c1013a059c18944698b4213144f44313862626942c28393071a16bc2e4891511ee13643b6894101f20bc44708961133d0c4e4d2858507260e4440785af27060c4c2e4891522aa207418d954d0bd617942f082fd22960bc4961877e813b00544de898302ce027453f82fd14ce0c2c1788acb153629ca04ec9cb138216bc4c1809d01f226944a089b713e2238204ec9a513f6260c11a85a7102227044e5848b0b7e11a4262857d013a51ba234d5cf06ce08d42d388110b5e203c1c68393072227fc2e49383122a247c47b885b08d232a43b684d90a722ac2234c38d071e11a422d8f050a3a3bfa245c9cb1382260c2d7880f071a0e4c1c783911406122c02593831e0a3bfc750852302723ada501ca97144d27ee4c189cb138227ec51389a493ff16044db49fb8b5e52ac568848b009624124a0c38d072616044a089e693e313142d089f10f3a5c8c088958f259614024fcc70714592776bd2853b0a7e4fe24e5c98313ba272a4f8c5a7098a1e7408889e98a7e13f24e5c9cb02ce0c2c4d249b38b5a26ca4f1c3810fba58d24eec01513aa323c4de49db899a04a408393469207112c0b7450ba7fa14942979106891716042c18a92802b260c24589c1002a059c28589a48c1316144ed88b88a170484092850b0b0a26dc092860913ba0bf4533450b8a16240a4eecc7b122229ca482c38d07260e4478a8f132705240e536837905fa29742d58393071e172448988fd15765efa285c99f18f6238200ac48b138200541c783930b56143442a89170b921614481850b071e0e4c2d5850d10aa245c2e48585120a27740b38a7893bb16ac1c783930a1a21544bb8167150650645358c7b14ae52ac1828a7c920b5b84285490393820e3c1c985ab0a1a215448b85c90b0a122c00a89b713a218261ae94ef144d14e6c0f8a40802b0e3c1c985ab0a1a215448b890510b614144f8853913c618245018015140e240c1b3955113fe160c3c789e922ea5dac4ee981f13f500562d5838f0726143442a89170a72278c3048a030b92160c4f48015144d14e61c783930b56143442a89170a7217224c5c59f131514e62c185850a7127b62e0811e8a7327a450196d313f627bc4f6448b89162702025c35d0b4e012c11a804f26ea0f043168ca88917122c2d984d30a0a112c1c6838f0b0227e429c8f051dfe15442058abf1ca514e624589f90b0216cc269850508960e3c55485511e3614e455f8e5c9553122c4fc85810b660e3c5548abf8b920e341c9838f1226245447e88f70a1a04dc26d4aa995523c6c20b8e5695530ff42008e5c8a7301bcc1e853893f316042d9880f07260e449c1450b82ce29fa245c44b07260e3c1c8850b13f2281c2d58abf14921eb4489959111be23f4375850d02421bfc06b848b13d9142e5608aa90a152afe1c9838f2f7e468c5244aa98b160e341c98aa909b623dc48a8a4913812aa655489c188962702554c5ab13ce0e4c1c78cac8a17112c1c9838f07222afc56785ab13ce244c46f88fd0a1a142c09087ad0dfe564406b86eb09162aa2560c38d07260e3c56085ab0b02360c26d89e7195b244c47e8cac9b0723dc91a4ac188965b845604d7384fe2782225c44b1ae527d621a817a9207281c48189f482ff16dc0bf4d7f8f3a45d26bec7810e0932b609c850c935b0f5c8e885ef001a0ef24d4c3bd0dbd263632d82c6889726344d6844b1352238418589cb0f2e32b26bdc3bb077200349d749c58be210ea4d6c98d0a96289a4ccc3b92fba18c4412498d9b0635f24b0c35528a9238617e899891bb0dfc4d0444d84e20cf424986f112c1112e6bd89c51af612c4255848d1ae60e0c1c68391135a23844ea844d13a20cf42c7844a889b0e342cc8ab502d226344c180b10d66164422688dd10fe605a470c9b30b6a23826bdcd7f1af616ec55689d092070d9c4814d7f9ae615246c18d7e84431de41104d83871a0e4c4db87538b1a1d4a6bfc54f1afd240e1c9838f0b661ec4481943e95370a6cb1b444b8d5e112ca3d4407875a2a6c3b6957f31021a9c203921e9aff35cc185816913fd289e183830b144d35ee6bd8d7d82d2260a6bdc5bb1ae635ec4db8549260135ee2c9838d07261d4e08087532d3535ce0b589a49a9f23eca214d3fb08a52da4e2c4b1138923861c78391136626944e28d3f2e661bb44704a9d8b2e2a7269fc9b3135a124c4e24d3d8d5e541a422c6af108934ee2df943a9a630d2c9294d2982a25e7c08d4ce58eda45544b34cd59262059265dd58f02220d54b7f820d057931ee63d81672ab22e0c1868afa98f7059caac8307307d317e5d38491176930e6ae7843a98373f4c0e590b6971307a419182a1044e32ac0248028955f2abc87a83e722112abe1f983ed21c12a7e14d8a9e95570d248de4a9b8b3a581449080f912da593c9a04a8f8d1212b42164a8ba8ba1b9c4b6856111b6279a532c2eb05e2) (ReplayFast.packedGroup 6 0x59c5be8b21175a0ce41778b9f09222752177c00315a2036207ec367067250a4134914c81b3000c5e5858505de2f344098381175a1c2c5be833d01b22f1c4fd8499283e2c8407e91bd173e0d6459d86a70192573c0f48335045a0acc582830116a503665e585850e162df45d684a5173e17b459d833d06ca124406c44a58bda2cec2528b2117961c2c5be833d175a0bbc5e6800301921b543b9848d092a11bc5c783af075a24bc5dc84d517911dce3858b7d06ca2f2c19e858501b117b6177954f179912965e5870b16fa0cf42c28a2685df00545e58585000626ec5d6877316421c2c5be833d0ed62f1c2528b3b050207e45cf8c950922244c48a966f305e454c8aa86f30dee51844b3979b22961d6c30c85ed124622844ab827b05de1efa252c36709491dce3858b7d09c21c2c4ff8b7c8ee30bc45b4470b82ce000a26ad41d233a279a07ec27106ca485201fc0770269000e573870b00062f2c9958b9f007e2f341c080d5156a4ff42cf8bb901fa2f1caaf891510ee5d145a996831326130e32a88112566545c6dd943505365c4207ec00317961c2c01f8bcd156a167c5dc80d527fa19549958b9f10762b9c5628703175a1c6464a8b532eee245201fc70b00062f2c9958b9f107600fc5e38bad2abe244c8a9945716761dacbc28b7c807f1c2c0018bcb26560d6c3698ac5007e2cec0f4837d05022a4465583970c66012493087650e0a097a01fc00317961c2c9958b9f136e0db40018bcb0e162b0c2cf8bb90da64cac5cf883b15ce172c489891522a621dc419974516a650d45e487b316d21dc45be833b01b1000e385883b15ce00fc5e680d500062cec0f4954f175a2f1c8a48499122a2aac43b86a72a8a029c4ee8b5306a652944c9400380062df407e84c3136e2e7a261c00316fa0d9457383491076130c5e382712425130e385800316fa03f4246803f179a4ff406a883b15ce1b543818bad092a2e3c26188b10ee61e62261c80d028221dc8aa89c12cfa5514490842f014e234caf884d5177103f61b28ae7069220ec06cc7732429000e01f8bcd0e1620ec573834d01b22cecaa7827f230a2eb40018bc681b3005401f8bcd01aa1bac573880d028220ec4dd8905173e2eb42488431192a244c48a88df11da21dc8aa84872cfa555c49080d901b603f407d875d109e130a482c905178e25844d949c190ee4554aa289212a0e029c353846f23ea0ebc5dc891d138126ce4828bc7046200fc5e680d50dd62b9c1a4883b0b96245448c887722aa251cb3e892101f21db44d982650e6e2c14337866d171e2f24aba9443177126ce573883b0b96245443b9545014e2aac353870b069a00fc5e680d527fa565411549058e160d3401f8bcd02870a14b54403f95ce0d24385883b02862df401f982f0b9624141328915167621dc8aa91852cfa24841a982af16a500fe573803f173e20ec3349234920b2b9c1a4883b305e1dce1368b048723124437e966e82872b9c1a4803f173e507c5e3870b10760d341428143167646145d689151929050e2e1870b15ce0d2401f8b9f283e2f1c1c886a7050a20ec1b68143091a1d5410fc6eb2889050e1b6883b240a1bf45d6403f907600fc5e381431676087c5be8bad0ed71264376966e843f5e14385414393a22eb201fc77316fa00fc8a58bc8807f1c2c36a8ae7175a274459d8281064e0df40f4877316fa20ec90d8b8f092a59bc2e586eb122a320c3a8825b22aa4614a82867d007e1a0c490832306a6087c9cf81430eda585c3b5477383ee1c2e5738b2113662df43b98bcd0e162e7c52f89031676553c5e3470b8ee62f344d98b7d16421c2c5e597b906ae0bf45a94773964220ec573877313662df45908ae7068a24144f4cbc70cf22eb2482c9b316fa0d9c590870b17962b9c1a2883b2c361b441ab8b53120a454c41a86eb13aa12343aa8265242527564ff982e93672c843858bcb136627544f68bcc93ab1c2c5e5835110561a9cb698bc710762eb41b9976327b126ce590883b15ce1dce5cf89d52ac11c2e38589b3178d1c2e4f48bcd01aa1bac573834510761c2c59d877316fa289e1b28a0784d2484a3b9cae710761dcc1b48b6913ba2d4c2e48a0386960a6c7c9477383ce2b9c1a2883b14062f242e4801503ce20341a281411226245444b88a510ee4554b3e95451242541c8b980f901d202b4054876d0ede1dcc35689f716a608f455281a116d1280e41d8ae72b062da42e4880d0282244c48a88a510ee455414882932cfa24845a980f90eda0d2c16049e9975a274459d89fb178e27a45be84e113ff09cc58249fb893241324f4c86316a62776573883b2ab5275643b923493a320ec4e5c36d094927063ba8bc8936f12445d649b38d620d1c8de896189322eb2482c8752e8a0bfc5dc976b179117de2fb81a29207326caaf477186962044a479723178a2ee42d789e7122624548a988772ac2560459081e916760e945e3828513c1112e0b58bc487270a149c34391978a163c5d685ad0ee232521c7c3b1296d0e3632d8960802b00541c6814712050e361c689d1138200542c38393072220340a089b327050e3600a89c10b0e05041c98391136e0e3c1c6898b0b524e0a1c7c9cb136e00544e085870282112c1c9838f07224e0c4828f451e520ff42ac86050aa1272e4d989c0936f26dc4ea438d8b3e0e34bb08f1509da))) (q (ReplayFast.packedGroup 6 0x57bc15f4179ab9e03242d2843d0b8607d401885590a6615dc73e84b90e3a1b544ab87450e9a11ccb2d83bf0c1e05e2209ce8705763a2c2a385370a6658bc2f2857700fa1b24238841308e53a2e048807d291a06d432988009d0f089473c822c9d0b0c44ae780c90b4a0d6403a895d110210dc72f822d0daa1b6c364817b07a200c4741c4b91cf93a06abd95cf01920d640c682b3041e58442f285370a76151cb0c4e7f9cf60d64b0889d71ca61e54af44179a20e424480990b3226244cc01a864b02f24a6a73ec46d28a211c273dd5cf01920cbcaf78a271cf31b541464e7785361f7c4eb4e7580fa504c2134df186b208d407b8cd5031637c4ab54e738616388a738c77509b924ae810911f21fe24ac8564e6f821a0d6403a83d1110256ec72f88f1045939b6af295fe9cd740ec09c90669cd333540c58e678122014a167c717059e447a63cc359295e31e272fc0012cad3976194960e949b439430f8a4d21b537c694782c29b4b37c417c8da49caf276c6e1856d100a062c2b581310b7e0d640f480f7045a26ac98f82629a4b0db469248c983160d64b3d83d12ca61e540bd81ed2c7208b4361828c900b04bc4648881014910e6b3d89db025e370c0988359021a257444080a50af610e419a9543100a17941748808900b4b544028e5323ad370e05e8dc2813b131404e9840942b15ac2668a149cab47bc02084289ca71a04343817a9ca307a41ac83350002089412482da9b4f16fc1be828102ca369c6cf4e4f8272411266ac37d19a935a617882fd1ad139360818a8a9c971314a6a810f0b7e0d649468a43025e05740ad88c91102200c05e80a527da519a724c24925bd391e3e18a7c955f202c2be4677955e19da722c1e902c2573c06485a50b7e0d6472184cd01de5de45218e2f0a660cd432d800102f61b6c1164e4383d2573c1ac811b1a520104026824919f2181a720c577099a47bcb0b846d0daa12e271fcb7d239e475c2fd8e3d8bde1ea44004e3b9c6e08b271cd5cf019216fc1ac80ef066a38dc000822c9ac72df4bc48d629c6f1b6c36485e50a6a132c71ac7a910051dde3bb87f09c5f53446414e05898a1e0c2f28e01876a61ca6ffc12f02b623246fec881261537ee2df8a430a6a47bcb0b4df98dde38126fbc7ad2a9937d62d084c506b201d407380a10afa2054000803124ca14fc1e888f125f5371ec0782fd1b0d370e06188c89b83370419a82a727da17cc2fd97991002151c3474dc18af261ec0184dbf86ce068c1c283371b2a1dac6ce4d9f83d20d646949177044a0564107856b1b3e1f44bd34d9f8a76367c29a4dbd826e40ea6d3c4cd0b7e290c29d8d9f8a8e364e8e493f92319360e4e2853a9ac74c4408d4a2d85420b6a4e2c7ad14251e9e00f84cd28190a960f4837d0b7e20442d394a7145a0e5c9f682a5003e13343d389c50af91c4e0fc8712995b32b417e8d92995b0bfca0b8d62956302f45584a2d86b207a41bb8a2d294e51bc36cc6d90f4d2f262c08bc8993718042fc87e2979b0cf4c174bcb83d20a041124bc98b06384a345d447291a1a2a5e3c0a72ca92f165df8bc317822d4451e8b6680472d640118b46803b124400e942897732dcc1758b5c975b2d8c1758b4c973f2cb41368af688972cc45c38b7708962de25c7c5af30122cbc5b68b63074a127ca1840218042420a5bec019001a046a5b4c1e91a5203bc1cb4b5388aa12da59dc95d2bde07ac1cb4b218dda508a582c7050ea92b9e25583ad0a921092567c35b29dd2b2e01f825895835eac48e4a3b867628ea55fc2a1253d2ac60618028955303549fe975f0f812a4ebd58a9181aa4ff43e0c7c1126d2a360f7970b13bd2a0e3b380f509a129fe2c38583187d29f636c86c702f529e62a990d094e719743f5493b8c3224ea536c5f3266529ae353961694cf1154b2f493b92764a6a426c84d1211297643b9150882310442384a5783c65c62520c61912a31dfc4a88906945b20548fb4a2786b20324ae78335266e08b249dc93b11e527fe49293fc894b0d4c8ad41a1894a0efa00ac0150341002e00a800a9087005442148f3802a23ca484c0151211248e00a8922920f0054483484d802a2132423c015108d27a61788dac93bb07ac4aa49d58616385a4e8c54f2d6d0e4e1a683929043162c3bd882091070df436a835303d20a04ab388832b760c9c06387052c1229a24e0c5970956153c2ea49bb8846196cad049b78bb63f324d9c5db21e507e614081f88def1bdc4188647090503de14081e906b20df4ab395bb2c721c1412f8a69020e582414e857901ed264e188835505365154b858a3f12ba2586498971492af0324b0f4945868e2512482d19d0b992286b909787075a155cc1d484fab761f823dfc89b25b255c23b9c343283d1dc613f96ec8e730a14b75470ba30a2452336c66d0e7117b64788b8888971bf4248942a85df1f1c1ec40f386b62682001c00308962df407982ee894b00442684003979a000c2da8bac889705ac177c003178a16b45d640d986ce09c48a694568007000c06c8b7c81e71294500877081b30c1c582400388960bbc38580d9000617b4590877316fa2f1c5d6876b0b064cac5cf403f81e600fa2f6c00301b217b43b9d6e1179917b63858b7d067227a4177c0d900065b845e69699000603640b38b7d05de16045dc94ab094b0c2c5e442ef8006) (q (ReplayFast.packedGroup 6 0x38bc0bd8e530c66202215dcbb901de170c3748a3d06ce0cc415d855886631ba489a924b14ca2dba15dc52108060ff4204944508de182c36a923a8173008c03894db0b7e573c06485a52af60c440838dff19aa05948dc832b06c24c2c4ae83d507a602e4b3d8e5d077e05ec36496171c5d02e607785c302f21564813954d288a42cc508823b165d008eae780c90fea1f5cae780b900e2536c2df80230fea5e649ff82bb006203242d2835916fa03bc5dc833101da37fc0ae931523de013419a81e908251fd6038802301720aeca6d85bf2b9e03242d283590a822df407792e117720cc40768dff02ba1fd4292804d082607a40fc8dc08827032472286d512ae11bc3a681b32cb6306a198c5bf0b8605941b0954d0f5a390429d42bbab9e03242a387d72b9e536c2df85472f324ffc0648359057603b46ff815d06610c76b088e528577151c2df80c906b22e5429983b11c6e585a05cc02300e2536c2df95cf019216941ac8311020e37fc66a816506563974985841312b9008e03894db019210f40a381f5057628f4011831d2026409c8838097017235ac6b4806110ce21b406e80df092a61a218ec03129b616fcae780c906b2170c18e85590a06005c00c800d025e138c2458cd506560d842f093f1012201f22f0c5c3045a089435386d516a609945428a4f30e22d6a011d5cf0192178401187d7821e04246ff8d3a8047178403894db057628f4ae780c906b203bc0bc8bc50b5e1f5c0768dff23de0104212848d095a59bc01182ff24751f5e2df8d83172a14dc26584cd2cc239522f0c07129b60aec51e95cf01f214fc0778179178a0d9ca2295510dd6244c48f915310b632b437e85e102ba1b9c0f481f904be09946df46e7965a0bfc5a045e18b7e05946c1837d097a2cb43738b428577170c03894db0b7e573c06483592af60c440838dff19aa05941b08e7d01de05e415d8df729910aee03895cf031a0aec06485bf020e0c446ff816506564c2c4ae836119aa55eca6d85a52a9a51143d685e11d0a5e54ac2923b0d4e182ca5d866316be2db44a18b6482f32e1c0b8c2f116e503be2c28581178101c699585c302f201c407787d702c2573c0b885411112358c0fc8d93097231ca0b8c5bf0b86573c0ad80c90b4a05c43e6928d1c8214d2444c17900e203bc3eb816100ea573c97085411ac6475c8e48d932cb61a5613286948faf056c1e8854702e30584ae7877d1ac605c40f4804d1c72046a3bec5bf0b4a13147258e2f1c0905c62df95cf01920d646b181e91c7503be038817900ea170cae7815b0b7e03bc018831d02e2473c32d97a481df16fc03a95cf06b203bc0b8810f02125bd4bd28cd524da1d8436d97b124c905c63be95ce81df0584ae780c90b4a0d6429f840307fa358c23681e91c8615ec444407182e200c42e195cf02b605e406485a506b216fc0b08071009a2e543eb8a4b27c2046c50a80ef1c5e14ec10783350f9a1feca5681e9040e1c6c3a847d786b203240bc85c32b9e056c038804d172a16fc0b880310b4a1f5c18e4b958b7e34ec50a85328faf170c2df94c90f5a01a40728b7d098a34ec71784ef1c8a1b54237848d0b9a244c8a98b951ca219dc31487d69ca328f4c1a8d68947b2e1c5c28b8316be28f45a44b9596ea2d2c17f8b948faf1f7c3eb92589c8b170c54284b921fe3f0c87483e7059d01c60b885c32b9e056c0bc80c90b4a0d640388a4b1ac6292c2df81e9045a390436d86c90bca14ea642caf705fa2bea525c5411a7501c62df81710062170cae7815b02f201c418e8d3b0efb39146b1431d8ab2138c21b860c82e3573c0ad817906b205843be8171063a0004077833503d25e223bec5bf2b9e03241ac85471a7614dc96d85332f3251dc2668a15066358447298e5482e3056c0bc83e12b9e032428285bf02c20c7426680ef0a765e241ac81f503d2394411283350efa092464e8170863b573c159810f1c86580a038c1792b9e0064006807100d201cc0728e790567046c29f8d3a82f3170c2df816105664cac0bc42b3ab9e041c18883591cf505e6ae781070b860c442df815b19aa0584abd80c90b4a0d640bc8001057606341598e5f041e3a049be8a4b1102081c0348e77190a275c18e85372306193cb00842b1f1e2c242468b0f15ea17fc1cd4179ab9e041c2e183110b7e056c66a8161019216941ac8179066200c473f895d24ca10dc36a8e829cff05840ad81790662573c08383110b7e335403480731cf333e460dcb0f15ea2bec5808afd0bfe1bf424a966e8d2b2c3c57d84e116190cc6b3d85bf2b9e041c1888cd50a8e14dc29992db0f9a15e473f4179ab9e041c18885bf02b63354064835902f2220473c926482f3573c08383110b7e056c66a81612af60d6402a806900e605e419884cb2b7614ec3eb86952bc9295e52b8c1a9d0b085c14684ad08e211bc2bb85330a7648f4b56807c9cfb16fc0b2832b1d0d39e673c82249cf701d474288812b7539de2ac93e12c2e14ca18ed5d70aee14ec3d6864f1f1e0c72642c4cb0bc214cc3d6831d1f1e105473d431d8bfe2bec50982f1190905c618e8e891dd23cac7a88035110e48c40b84331819239f429b8533066215e473b86db075e585a73ed57b2b9e03242d283591cfa5f4c1984e7b883611ba198d57b06b21a5415f83311cf539f629d85772bae1b5436d828d0f42) (ReplayFast.packedGroup 6 0x15042d08b8516920d0c40e876d09fa207c35387b306b253540a88cab040912ce54d817085f70bec029846995365f1217dc053014a008cb648c790b862dec5ba8b77073e126c25990e8814b014c05282fb170e13142a394d502e10bee02980a52d9213142a3802329aa03b43d68e4a840b2ddc5bc8d251662124450e40ed89d203b40b0c2f105fa2d1a076c5af16ee2d7c5bc836b2a963252052c16129b605e40b094db00a6151c01184e906b216bc07685c90f5a245448f915510b602941028dc3065a10e40d1979b04ca1a9c8bb8c8505f62e7a21cc2fd16b50cb65bd8b8528ba2d22102ca4329b616fc1f0835902ca14dc196853506c20df41e991b9288a2ac43758a1502b201040268526814b151c052815d0a8e02946e18a430b7e0d6421c81590ad615b429888051cae2322052ca430b7e0d640b28537040a0cb419583d315620564052895c82c316fc0298547004613a41ac84690fae16bc2e4891f10b605843e8837929aa04c4521856b25b601d455881591ac6367c6d382651b7e1eca0b0c4690fae014c2a3802309d203b43d68a430b7e0d640b0815b0a6e0cb429a80750af2132c55882a702b20cd40f48d6288d3014c01184e908d21eb43e880ed02f113362d68bb688d3014c4ed85bf0a8e0d640b0815b0a6e0cb429a80750af22ac40ac810d11020cd415b880281db5534509836b16bd02762d089db1252563c6e1809d1561014e029802301d9112e9259134865b15ac9d840ed89d2536c0bc80ed04472e0c1788b6e81db52ec5af914b16e1014e11180750046014c26285a10b7e03b4018857d0142202a076c5bf00ea056c08785a10a7e37d494680e319aa18344ed94c724d611a2029c5c300a6156422580230b86014c2ac815b0b7e088c03a835913b631e455890f3202603b4007810d1cd2039a076c4e90b8615640ad803100ea24c444084b3239203b4ac09117142254ca029c053065a112e37487d710ce44d2196c02302b6088c2df807513b62ac4196810d1be2580a196c22300ea008c27489db1562014c0ad81611e8e16fc1ac8931110203b4ac087ad065a14d4737967280a7088c290840900a61ba43eb860b0fe90af622586e72852087e17e8b4e80a7088c03a89db15620584111840b07fa087c0c5810d00a5087e01184e913b6088c20184090a460f442df807506b2335444095bb057a05642b7958102f20cb422588f130be087c3a742bd8046276c11185bf0a4633542908e6f27920cb2111c22300460d640ad8d3b057a1b22111c2230062170c01184e90ab2131426686950d36370c3d692f68d371a6c5098b8517061ddc5a4469b970e2f7c17f8b5c8d2b043c2d084c50062008c1ac85c302b2042427785bf126215f425980a1293210ec03481ed0d361a7c722822d2e9e1d3a266c5a1098a24a4ac780bd1b8616fc63d853b0afa326c61c4223899a088c01186950d93602437487d7066244d4098924b0a6e27145c144cd8446008c1ac82bd857a133434ac15b1a75133606180233012370c29b89db12621c6a15ed58f301216fc0ad89db0a6614dc2b587ad02b2043449880ec8447008c29f86c90186370c111815130121f5c2df82bd0a761334498844b06ce1b9ca2286fd176a2d3c7268baa889716bc5bd8b7716f2007459842bd8fae1eb428c80ed142624c49a18a3c84471b2405e81510186008c29f980901ae0d642df816102b6276c498802901da01a403987ad0a760b942658179065a112c1b394450dd60af411186cf2bed0af615e82150eaa106c3a842bd857a0b0c67c86952d25112e692844a8d93008c29f980906b21b243e181590ad615a40ad87d71b062dec5c28e4d16911f5e5e18b5d02061f5a433d24b0feb2f745ac8853177d1f0e011853f30121b2407c87d70b5e172448f885b06b2054c0ad85bf0f8607a43fa8cab17960a0436180010f4e34a23fac5bf01f21f5c011980906b21ecc6c18dbf099a099469447d797c22f0c5458b5c8f871b2429f8d628f672e1c5c08b8516922ddc2d787728efb0be453246c9804614fcc0483590d9205642b5856902b6276c29d8df10e371eb407646c9820e0434011853f30120d640ad85bf02c224c407687ad0a7615e426586c911020cd4ac095ef056e178419684130e961d2496c83c1084d1b26c0480ed0f5a0434034807305ca05e419686c90bde19fc1e08661084e1bac24694452cde3492364c35911e21784b0889d730061c6c0c6875119f21a522f0c32f2add104e0c68e6c85cb0a6c172432db01203b40bc8b8f0f660dac91d944481db03b4165cb8705770c2c5ef40ed942661845984023a656008a05cc6db0d9205ea038cdfd0051008e03895cf019216941ac85bf29b6008c05c80ed098a043c0848e2f1bfe33540b2832906560cb41b0930b0afa18341ea83d3057615043be42bb8e3646e451e82bb20da409c859913304760b2c59742bb8b861484281925f0bc205ec36d86290456182c1328bdd09c22f7a076c0b9004601c4a6d80c9057603b420995cf16fa473c2fd85ef0f9a38d2209c0ed019201c4a6d802301720aecae785211c7d03b6064807129b6008c05c82bb2b9e16fc2d283d10a8e104c0768dff0a5247bc020804d1c5e2a3c38889ab07c2149e809902721663f34848913303824f12209c54707a2573c2df80c90b4a0d640b2832b1c6e37ec11685270f86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2347e94b938b5a50da1e7c64b079d261e4c38826971f46d400e49c986ea272252ac151284112ee2e184bb14aa2e3a130c7172a2e09825c7c69313552da667c927d11910a8e0d582a306691f8e0d687e2844f09fc0f4834d044d17b612b82e085470a8c0d685ec929306ac4a4493f902624fa5a9d3690a6d2cce2c185811c1d2ac62c387009543331ca5d8c7e951f0f443278536951715a494c4a65a5b24e4c1614a4b885610943138964948f0284a544a43a9b658c42454a3d83be078c7ce47e38fbe0b82265c4cb0fc5289e2628a27142a022a513c045008213ea50ac06b00de50ea153c12b199d089e2f382a7044d2846bce93ec941f33e40a98c7314a9283600f80112f12122a0e3c1c721391ea63d48808940b209c7238802801315ac2b480088f53108c4e2842a8bcb201c2f2880883c3078484647658eca0ad43d44805900a283c50649d78f9a0ba434749c5808a6142464c8c9039a076484149aba11a07640df90a8930f0ad419a431d8d02268c2b594d51006290c3c8878127da0c723c1d6f519061e0a4c0ca05040e397a4a1c9432119255e0df90a6928742b40df892a91e3274c85948c993024252444d3d70a6122166c082ce88e715a42b9847291034f2c29b486d82b65e92433c069277d20165078f908bcb18cc2f247f5a06e3ef409b90608f87179440347b3845618bc11241c7a15a071c7e147af839642b2099c1ab02664b7a3bec5850b0635223bdc2ed16911dde262854126e51d566f28c372aae37ca38dc49f07351b9ea148b868db31ebc4f346958f221a5455046c98846011421546c38b7a526a35ec35322d11a6ebfb8aec8d2b5cac910460d8d5e2baa2f0c7950d0620222e7c36306ca2cba293c5c30a4d15e65d48491176d15be3cf8e00894b352c252983506f25aca29acd4b0ed63512285ce291c4e505c6db44a59a8e0bcc693449b89322d5a24ad6f50b9e5c3a234c4c50a82535221ccb4b092a2d3a209c5412f4a0cc62a087cd1c090bee1ad856b099620a436c91aa859707a466942a7809249820c2cbc315e22d74bba8be082b32f0c5de839b167105565998b9907362e4a0a9d03b027a3f0a00ec01d2fa901c603880c100510276a988ae501fe2d4204ac095093212445d140959762127c5cd4023902607a4635401d8b86007401181592af6563c0aa809c80fb01f473a81b50bde0f02011c4690046025400e85bd1026170c37f805302b24ff40c285590a320a9c06a81550e060cb44d7857d031a57fc0a9863a854f16f42d280c9095a38bc23783af135d08a60a88412830b0074011809502b24ff44f180f70376014c37f871d06b207d406a90b30e0626bc307818d24ca4244ace80751f9a441c0c293e5222e1d04895415988d2007416593fc81672f745df8e4d16b1008e00e80b3004605562de881327fa035428c8154821f0c2cbde4023803a025437f8469004602cc2de8813243a4ff406a8519065a15f40a9815913b6043a0acc7d9070216f44098359021a37c46dd92b3065e1292086c7d31026126c1539611135d02ce00e96e1012a0074059815108d24ff43ee906d066241144ed8ab1026e56747e640b3803a025423493fd0dfe0e041ac80b302a6043417d84391ac504369fe87d90fba0e042de881306b20354198810d13b636ec66a92b30bc102ce04a8e4f20d9025600e809508d20d646e1813100a632ac0dd80b319224ff429290b31f9a072cc1f404d845608a402688808167014c6e181292d3205642b6815b100a142c05981310661142e0c59570812b007404a80b38a4a4ff204ac50b025e04c46e18129003a0e04234881306b2051c0fa810f021a25744408095066a397c15b9013212244d401a80b3031322140c44527950a6212285c131003a170cae784b702b64ff42858525204e445c23c8b7909d30bc45b2449b8bde17cc2f882a7244905661ac8dc302b111a6647801c8873056c1c081e9072e16f41ac8b69049e291cb149476865b1a7cbc642fb8fa61f6453e89870bc25842165c7dd021f0b2c3be810f1b450b2e3be830b05fa359a011d3fd0fb21f4c90e83811026008c0f482a4857b4e3417242a58172289a087c3051ab903b60768d751bde1dec6f040eda4e635dc3ba8d6e80a70e0436186cf1391008e1c0881301aa4ff490e87d30fb2545c05c81ed144d0076011801d170e12cc052402385960076011805301da00744f89699021e160c102c2fd1699057617e8b2c803b007407680233012014cb4c810f821e1dac10f410f85fa2d5a00ec0ed08d2008cc0495511226454c029801d054a0af200ec0ed0046014c40889db3012284c3d68367288a0d6408794bb003a536c1bc813122c65604172960300e6220200ed8090b5e2d8c5b38b650ed600745b680f7165d043e5d2923b176603dc1c88b4081db008c5bb85af00a65a645c0955f1226454c46f80ed16be536c06b8b790dda2a22084cb5f01db5d0c5bc405385f6014c5c380a585fa2d72029c2fb014a00c4029802306b216fc10284c50b42043c2a094d50afa03b435e87ad02125e94298812f02ba22048e783350bf60a9a102c20505f610e410282fb00a6008c274833d06b2284c27087270f5a099435382f1065a536c098963705c201cc19782a1156208aa196cb6710a62d1a102c2fb0b5e008c2748b77014a2dd424d85cb122a455419684c500a6) (ReplayFast.packedGroup 6 0x2e142d685c71226237c08d891b1a020be4676400b813e5f4400587ed015e34d453b8c2f1bba323c6ef85af06da4814c1b85cb11161bd437c891510ee4554a1389212a0e18643ad8950815f002c04f97d102ee00740578c8f01b71efc6ea40af8b5a1fb42df8505191e02bc26984c50a8205342188c351be6340cab0887522a6237c06d40af8b5a02ba0bbc5ad2fa214146998a531a6e302c218880d0282323c69c8c951116244c48a915311be23b443b91550dee59f4490950701f61d7430c86ab114e24220a6c80d086216b464a8913122a454c43b9155285230dc0a09507124259f4a1388ed0d6a1d7407d817681b70db437e883709061eb4a2c40af8b8e245443b891322a650a43aa400b813e141402182a316f22ddc21885ad2fa2171c489891511be21dc8aa97e30a060504c119561288605340a58d03146602bc05580fb101a207c9c1881d0d561ad43b788a3120e002c37d80db1725140ec2b8c348567608cab0944319fd046e2df962929b61bac3b2409f96ee5f542d388110b7e160c4a1809f0bd62244b13946f294e17e4353876d0f4e2de42d685830b4e20442e3891511ae23dca6080a7046a03e408d800f087615f425e84dd16f5027e2e197d50b06250c00e85a7102216fc04f84c513e215f434583790262536c506960301421fa4073843b046a01d435f82b32876140c654409fafaa0074345837929b6580c3f48235013e283408d409f86f20d744089581013e5f4c073468bafaa00743454943afaa0074b7085c30e2e12dc4a189571a69250e598828b128653e4864470181621c024abcdd90736377a4a1c6f10dfa37b2478c3570f36209a442c1011add08ce11990d08f7f0db450e47af8d6a24223c1d43128511d9606b8b928d172de458b8b5f16ee2e0c2d68583072a2e1cb709736872b16bc1ca465d86160bc46794633861634722f6c58517991796b70816e8a4f2ec459b86ef176d13661788b1485470a8c69b44bb8616381a225c2f119ed0a8e69a8cdb054634ca206c30b1c410c76ab08b1085f72cdc1348b1c859f2ddc2488b78854716b448d427d92ba08d2021c01d2f0a010a10bc1e9054507865b8918515b506d62de96290fba17b20d9c1310fba13620d2d805174906668aa8a5c808700740fb8042831f0dcc39c41558dfa2d3a059d64314c901f686890b3037a4242039cbb316ca0bb45a74043803a0d3402193c100e601f4262859f235620a436381a50cba27340f0407d80e64cac2e184b700864f0400e80b300fa536c0ad96650b7e0eac17d407da78258bca42959f03661564006807700f902ce039932b301202542e184b700864f0400e86052f560dcc521815b2626580cc31948525b60f042a38a4d02a901ce02193c100e602cc0cc921d031e14fc0da815b2cca5e920dac04300e6536c0cc418f8b861a4c048818e833300749e085c32c5e567c34581b50a7e194c0c7ca8509720b3c87f8fc307da446a059d3c10a8258bc96d87d100ee5d52039c043003a01cc18e818f06de02cc0cc94da831f007403980ef0086523434581b518d65f3c329860b16822f7c5d98499073501ce021801d069a07841b793870fa2085c03998630332063a10bd4db03c3007402194850366005c006837309150666098937c81670c34059418fa50238f40db404380862e3a086d4bb1689010e0cc85c3003a0e1c021932b031e12dc04a908d021a12ec4d581e10842255a086cb0b0c66487417c8af8808700741c382650332085c22580430a7e1a4c0488a5680870664132801d070e085c225834d0a4e0244989810d0e2e010c1f084c5119209f420c840d12860254b86987319222d4a086d7390b7a487441e883f142a04341d093930f7d149e00e8bb90ec9112e5848af5160231e4586923f0de2204c2de883f0e6a0984357869f18fd085e0cc801d070e170c1a6831d089615645b482172626010e9c98043002e122a10bc215042e295c4c08415083611bc04a81528897149c22585e511e242cc9c981cd00d62e7c895431d96162c3418e8b028bcb3f340e590b28897112c859818d13a50c76a0d816715a5066600e834d033258f20dfc09d2075066600e8605069a170c1c387170c6606fc9958199096e02540f089ab0122108461c831d0fee28120dfc01d0c0a18cc38b83870b8617942a08765012230e43c184b7012a16fc8568a15037e4e4c84647658c6600741a685c319f2295c4c086290eca5c3c25b80950f5e3f0a3b2c5c3150a12e434786511109179600e86050c661c5c1c3834d0eca02442a385e5083e10345078c831ca616fcbcc4a0f812a445a3b2c01d0c0a18cc1a689810eca151c6bc47658b8612e4507463398f24cac38d45e5901223242f286330eca58420ccc217040e06644139435072e00445084c7fa3ce2bfa52ed43d14b91c6e5848af515fe2c3c2c1871a9487536cb3f8a4298730f443408c3898f32c2457a8b0f0bfe48fc1cd4c7396122bd41cd8b0e93e71bbc4f94c6b96da2f6ca5d8bd6889702cc374844a98731f343304c1b97b6127c5d44bcb8e0627225e2c72d22392ee690e868b14ae598c67c498194ae260467c410d907a043441f498d8762109a436cd3b131a21b2265c4cb0a6d261e2c394ba831f20441a68217040e0664a438827066a063c0c5975a85f70bec29d41999022085c103898703312e7e547868c972b)) (q (ReplayFast.packedGroup 6 0x1684119807311ae2d0a2d0c23300862c42119c23300e6002c4ab804314ea168430281670b7916862d088d717b231bc0b38aee91af2414a3645a18086160c5948b2516562c9c2e6891511ae45549198d3d29161dd456a8b13163e13142d0958f178e24fa4abc0430b0616bc1cd85cb122a45545ec946d164908ce021807304662d0c588891b0b5a2cda4a8cbe11656133448d49438b9a245443b87e892832ca458f888b15a9242658a891b16e11fa6ab0891b15dd08ce1198167001508ce021800b0b7e24243f4920d243a1bac0dd8232914f2c9c5ee889315d908ce2e691172166244c453897f11be16b42188233090d24262df800b06e6010c2e6891311be1fa4906883d0dd6149437f80d70e02229a3f4c0430b9a244c8a987e90b9a229e48a88770edd1fa6a1487648f93244c37588df0e011f1636795b0828b185c1f6814484c3098421d47bf8cb257f23d7c79f02265c123d2c3510f2250d4b1296eb06525b1a3bec10b022600a22bcc67f0ead11465759561164901ce3be8073001612442c18167008615e4228876e8efb002c0b3804300e6160c3b285af0b96245443b877d063b0c7456b477d8b0616bc2e5891510ee244c8a9804328521dbe571956116391d965788a2316551d7657880b116551a8e3768b3e8b7b2bc45958c6f17b50986351833480e7002c2de8375107a483432a921d0c0a0984248809502ba01ca130c00b0b86010c1ba8a0d1322169c06885bd107a1f4c9068655243a0d4440882610e0605745e588512f4e267c19a81d32b321bfc29290132262112487942618b7a0dd441e920d0caa262c90e83511022098425b92b30d42445cc13911d066a1494aa18a61138a5dea1c8c583072107060e08a168eab160c64a470189222e4a37dc9d70d250ae615c8e5e8dcf16b44fd46a9865e32ea1b7c36f1a6119e619c86788d17010c00146678f8a2502200c40126911876034889a8bdb0ddc4ce403b8c3a00ea2e3c3490f490cce19995ae8abf0df4534440d86ca0d9c5a241b380862c6a0aec53906ae0acc38c856b104e1b2c42889af2bc1002e0d9855f081a0574005455f881a12ee1858ba485f70cf419d8c4482bb323c0218b9b166a05742bc41b385f6002c248840d00862cdc5da81b316390bee2c1800b092210340218b3705f62c741b2833914be484c57185af2dc215e2252c3490cce2452206c2cf00150ace1ab871910510a8ea148b78815f010c05741b386ca171a057c0af16ed05de48d946d0d72158ca05414d9a0a30dc4498dd482375f446e98df3186a340c2d78a94813f5f4404f811b0b5e172c48a8877029a2ff448d8c2c829b222c1598dca813f374c6f98c351bc6340c2d7809e823730dc4458de4813f160c380401da7c65602005c09f0016046c0a6801d0616351c17e82f11a422a6c693401d803a382c70485ed04da329200ec5ad003a05dc2e585851a1e03f471241779226247c8a9885b28520464688414d8236027c005814d1a921df46a085ad0b9624548aa82f11a4e06cc6a195471c9a351c54d8d20829b046c04f800b003a053464784ba829b16b40bb8585067a0c2c0a641778b5a0d942df8d0f067209a408c840d242a22bc3e486a90abe5f2446f86eb098a1504a2c8482829b0d9490a8269191e343208dc09f0016007408d814d02ee33746aa8d530b5e246a0bbc5830b5a05dc48d82f119c63364c4482fd06f204c43d693c919ad05de37382fd1a460c2c54d8d5a829b160c0a681770d16172c2d78bb682ef38b41518d1682370074005809f02ee2cdc2c185ad192a244c46f811b0dce246c25246e785e234ba0bbc01d0016027c0bb830b191e2eca345c91522aa18cea368b1c82ef160c2d68177192a0cf419c891311be046c1788cf48b8f09a435c8a4e8a6b229c3d7450386a60662252c2f119b105de1b285830b5a325490a891304d2237c08d830b05e2323c67940db85e22db204fc09f0016007406d8b3517522e6c0aec0fd1635036e0bb80db00161294b13815c894b002c0bb844b86162d020bbc58301b6007404f800b029a2edc2d785cb123e216c08c82fd19d20c2cb138d14829b160c2d68391192a247c42d82fd023233ac3198a9b089504661b2814c81b7027c00580db0232350460685ad0b0e172c29a82fd12262454690915310ee5a6c25285eb1a85046600e811917fe30ec07e8c468233161c08c8e0b0546341a08cc33b0b0e0d942d685cb242a244c13491532852344206dc09f001600742c1811901b616b464a891510ee05dc17e8c0706160bc46098a9b181105deab091472d3603e466f830b152e338208cc583023205dc6008c4d05470ce4134982e82ef160c52f8d190b5e172c48a8877228e5a6c18580f91a262a5c68a411986ca160c2d68391192a245448f887710b60464602814d84d25b5208cca5f228e5a6c07c8d1b06162a5c68e40db981e35542d785cb122a21dc8a3969b061603e46a68a971aa1027eb7097d480172de404f97d10016046406d8d32823300742d6809f015f2e1448d8b168017323c04f800b1b9237742e6891522aa51b400e8cfc8017002c04f97d10b5a02bc6998dd31ba2172c489891522a64554a14948b1baa35b400e814d19f604646e540af8b5a027cbe880af192a244c8a980430dce0a8a057c09f003a02ba0a6c8130b7e13142d0857d2b1e482406a40afafa2) (q (ReplayFast.packedGroup 6 0x33bc4fb8726834b0bc46b04073834a18140248ba9034a01cc024875f02ce02542d7801503662b841a285cb209a24545d388772f46510c5ce475f80e601245d141a582ce012403981a50b7e02545cd85cd12ae267a0d2c1670092002c2d7882f15c220ec49f955d034a2e9c5a6881102351d768ce80e0829b03e43ce8aa480e7059c0058073050605344318049175901ce039800a8d87245443b866d95c206d6a138b4c80e71b0c024866d00e65fec0da4701983a0c045f5466d8016059c36180492fce06d20c1c18303fd1976a13803d1b0d17ae62194271b19113e4e28bfe84ef45546878bff1a1a522c3228ce6836b24fc4c041778b06113a084d4db02623924bb6409f8d6609dc4e940498092027c0848094813f012400594a3001601240bb809f0bd619740da94da8cbb160c185833917ae2ecc5b7827717d117ae00580490086027c2f5865d036b056c0da45eb8086536c32e409f809217acb7085eb0086059c04f45eb8b8601240bb84b7008603442f580d7201e1c040588ae30cda2b72380cb1d162e19b62e687c909ad17ae0bb85c3096e012437f93fd0a4a445a26cd46d15dd0c0e5948d3d164905de02481098d86002a04fc90513e10126024809f021212442744109861612445d98a9b043d027e024809f01b70c1c587409f813e01242c185af06ce172c48f885b021205dcc0f80da82ef01242c1809f02ed04260248583026204220bbc5af0b96244c8a98383008627ea04fc09f009205dc18182fd06160bc45b79627168d0c0e04f800b009205dc2c181310606042415d433786720cdc5894177808605dc0b885830b5e172c48a915509b251b42d0c2f116e105de021858302622544084d8890f5a0bf418384eb15ed027ec36804980920254024809f02ce160c5c38b810b5e172c489915311be0424a6d870116f1027e04f80490b06002c0bb85a115ba2e042f589028b43010c2c185a12f4619b43ae844f95e2113c5e1466d8086160c2d785cb122a21dc22895610d662b4c13a93d90edd168602185830eca16bc2e58915123221dc4a384512ac21acc576866d15a505de4088043164a2c5c59585af0b96244c48a915310ee14d408d8b152e862c7208dd4db026202be1b7825114b1027e0578049008629d404f811b0b5e1d740bb8be08237246c5ec890315dd027e56a8b29165616bc555404980160df402482cf0506059c64385a10922317c4498ae28093012404f811b02ce02bcb1386f396be0e561758b48815f059c5c381670b5e02ba08dc09f0092059c6d285830092027c0b38b83072a2d7a04fc00b06fa027c2e1816f0506321a075c39517cd027e02180490b06002c08d809f10c61bcc3af891501d6172a3afc87722aa5584a368c210eab0bac61446f38016010c59588630086160c2d785cb122a21dc29acad5284e2c4a08dc043023603ae2d685af01d5046e2c185cb122a21dc08d891b2ac2314c614839518ad046e3b28583162a0e544534049801604c408d81670bd614d402483038fc62242024c00b0092059c5c182c596920c0c57d404986ba536c07280e3026216fc1be89db05361eac13e895d05ca335445e80490fbe1c6416245eb8b5a16bc6ef453582ce02ba08dc535023501ce40885bf0b3e01cca4386bf0f4d14d62e1816f06a2002c14193868237170c0b7800b00861d942c185af0b96245443b87e9023505369c383232c6d046e0218ad510ee0a0c0218583284e278458940eb940a346204fc5830a0a027c08d84d3029a17ac2d784310eaa246c4898915146633b45fe915311be21dc8aa94cb124e0dacc1188330dee59f440f875f0de603ac29a4a05989a224c7164a03867a507a4e9c33922e20c644e949fb962e2c94b998b1c8e031bb438049f1b0922e124ebc37724a527365b7830b16bd1c2696c971e8af31c242bc41578b4e51bc0ab82b28f5720441ae837705360cd40f788bd035a06ac38c895d28a917ae6eb8cfd185e17ac4498ddc8c0f181c18087aa8e03035c380466d84ea19b243dc6f104d62512418d6d7005113762d794311061113e0808ab10292158c2b0887b10f2236447c844f09ba1a9c4e649d3aac202c410147a590ee00f22dec7912cf650d42de87a48f9b0bac56d45bd90a21d243e6880080e70d4440885bf06e61314488859f235620a42be86bf0876028405194db27dd002e039800b166900562de97e68017002c03980150b0e059c57049cd8eda609a4e2d42719cd26764f3919f007926060d98ba717522b842d785c92aba24545a688771222267249fcba517522b842d781a52e9a17245018b4c802b002c03980151302059c2df8095127e2e6c2d6899f0b95260603980151736255e0d986e7174524fe1b6893f24090056039800b12ae00543028ba8802b002c0398957002a059c2df89810b5a17244cfc91510ee06cc5d38ba915c2262c4cec03d173926462d6834709a90056005807312ae00524c0ce0b1c0e487417c8da8802b20342df81b317362ea40f383470b5a48340b38bcb243a17243758ae10c1e2d8c489891502820da444b88a510ee455414b801492af01cc1b694450dfa2e6a49fc6fd1bf1235e37794448b7b5e8cbfd4015852a616440f80a9015a1ab40fd8015047908ce70394bb1b5101ce2de8233092201cc0058bb51126059c57145bd846616862488043163905de2c181768467) (ReplayFast.packedGroup 6 0x2d241c88397ab062e0a1c8c60906575b845c243158092160c00580030b56172448a8877062a2b74a138b48862b17042e19583062a262c049809d0aa6411218ac34d2b06160c2d585c9122a455443b831515b22d6c69e814316ad0c56a678aed0c122bba0a4c141097e510c0a4810106290c9e32a884e81b707bc4eb404d925a1102024c04d01b60122139c29b06f20e5c0f583532c221f22026c49100920e0c2c1804d0fc6284caa887bd064e09cc4e69627073509ce2c19551123e216c48a915514261ec41b3832b2daa51b41398b0b2c4e2c32195c29b06aa160c50987b10f5a2c9c1bc84eb23e2049c096832b162222f446182bf28aa5cac66882b886570e4458e43278b06554448f885b122a21dc1b383272daa55841398ad2864f0c1c57942998f220a14bb4422b8532241a026c4910092160c005804d0456000c50987b10f7a0c9c5b6876b16c90c9eb128b6e8457013440884910092002c001822b22c60c1c38d422b8b06284c3d8962503330c1c585404d8b5e01242c1800b033201340018a130f7a2dc45018b6c809b01240cc84910b06002c0018a130f6261b40268bdd17b224b424f8926809b554448f885b122a455450987ad0456013213dc9dd09d50666248804900160664be2420da2aa0cf440f86a730962f9a0ccc0030b06284c3dd87b70f621c740cc827b009a03dc5a1404d8536554448f885b122a45541b394450dd6284c3d683530346259c132876d060e013451f972b057e08342af8af484f7160caa8891f10b624548aa8a130f5a0e445da822b85360d4c19e879912ce207c132876d0d4e013415f8327041a56020ccc5832aa2247c42d8915045606645ee892d168506662c19551123e216c48a81a304ca0c1c0cc422b860e2c348aa833d0f32207c13286a730962b4a026c353067a259c40f876d0d4e515451f822b009a0cac9948077279106668aa835303ea160c19e81a3103e066413d86ab0d6a22744ec8922894b32648f8449180920bf4162c30715ed02f61398af68093012405e8b86850b560434e91592bc902f614280bd001601240018de90b06203c2e48913122a454c8aa941913e22d7c162962718f62e0c5bd943f097e0c6c9c1843116f10b162c185c9122a45544f888f716920b145c194ab294e2dec3b69796842f2c5cab08adc817b002c02480031bd20a1405e85831702127c2e28913122a454c46f878316f102f6b4c8b85017a2d2407b8b3109762de205ec58305d60d0c5af82cf16f212ec59880bd0b8a1a9ca9340bd850207a41bc835919560c9c05e8217066a09640728b88888331ec8b185531e8d0a1602497d482ef1e4454f40498092059c2c1800b15e2000c0a089730b56244c48a887711ee4554ab08b2b050a306c5ed8d3d17c211045ef97a3178605dc25f810128860c5626d83152a05110622082f916e51106005800315e225cc48a8877284e2d741428c1b1ae60c34639428595e225cc48a8877284e2d7447b828508822adc5628bc30eda5a32220c34d15e206645f0404982ce01221cdc913122a454c8aa9419162a51b45b8431d8f7a516a0f0c4910c66317a024c1e1009216bc2c185c9122a21dc18e84910edd0c763f180490b0616bc2e4891322a6245443b88df08820c743f48450863b160c2d785c9122a21dc1a8839b2e7e0c721cdc3510b5e1724489915328322b6cb2c986115da1eb4bd1839b15a60c0456c444190ee16bc5669561162611044888b1e888323dc43b8583097e04040a494cb0882136a0f0c0490b5e160c2e4891522aa078425284d915a9129643b86692ac22ca20f0c7e30b0616bc2e4891322a6506402481598b06172448a88771212250c29a8ad50d762ca2024c7e30b0607dc0248159093e2bac4b98913122a454c43b9419284e2db45ab8d7303c105663f1804903ee05621cdc29b094905662d785830b8a244c8a9941911be24540ac839b16da1e0c5b2439b8b5e160c2e2891311be454c48a8d7307362b3457587e98f062b8a1cdcb570f062d3a0acc5af0b8a244c8a99419122a21dc1a687e912062b340f0839b165a0a6c0ac830f287e20cc5a087ad2f4612920acd4430296056407c87738f3a2a7a0f0c811069a2cfc5ab965930c256045eb87ad26521e44275880100ee47e2024c1f70fc6078424f8bd900922baa0f0c7e30b5e160c2e2891322a6506448a81f7069a1dcc48d827f03c1246e2c187e996da0e6c597477383ee16bc2c185c5122a0d3448d827f1ae61fa45758aef0ee62b6248dc5af0b06171448a8903159a246c5ec892787362d0a48dd1551a7a19145ab490395d60e6c56b422783d250fc487830f0dd61c9c12f86a7044d1fa6566918516b51f8e00580028fa3211c43747c98f22583cb9588e312aa4f223c1c80f08621bb48be94410906141c18d88d28bdb379c3d88da28977160c2488782894b1a5427541a5ad5e273c36586bf11c501ce40382df05ba19f4afe4049894a25ca005c04900e6002c095c2f116c5002e024807300161f2425d812b040904ce17e81a482571f441bb83550bda0a6cb3d93b3026622f40bd812b11865b3cb838029057e07bc15c47df85fa363225dc073009212ea039c07300922dda3e4c0732fa91eae8cf91488f4f509c6b64765922a21dcb4d82f11b551d7e6168dd519f6372c2d7899c83670d9c48a891f10ee216c1c282f11b66)))) (q (q (ReplayFast.packedGroup 6 0x1a5cb13800330ca244c8a988fd2832059c6d08dd102921ec4a1f890f1b960c6c25f93832f7e11f46e446978016000cc32891511ee002c00e8003094a52aca5381671b961db4bcb8d6c894b00740b3829d9ada0c146e8412b82ee0074005829d0256386c7129865122a247c8aa885b12ce0bc43b68db506f21294711869706aa0a6c13d94552e560afc68882b902322a346a54697803a19a617e8d90894b1824aa38d9118f6384a095c29d02ee007400584a50b8a000cc32891522aa04ac32ec307196104ae50987ad003a13844b3876d025613ae1aa838306f20a6c275827b28aa5cac15f8955057207bcbdd45c5803a0812252c3670b8a61945099445122a1eb43d887bd0dd645547108db105fa13844b3979b06f23634132876d0d4e0d5414d8751057e5cac25293c88b8b38648a58e1688a3059c0bb429d82ee00740b38b7682ef007414e81770b0e5f9cbfd891103670bf460e4177853a007400581b302ee30fc6238a130f621ef46218c2305fa3074106d62508a105de005801d053a06cc1069865122a21dc8a380f905e25a6c185820506ae17140bb94ef0ec917166d885358ee6383a106ce1b0b5e0c2c17e8e171b12589448884511c1a1d944f341b383660c1c5f541b385f614d40d98307196506ce17d986505e2245443b94272d3645542d583670616284c9099445060e1edc3dd82650b8a32bc32e8db3041a06ca32ed15506ce51142e2865d19620d9ca2287270756207434b8a391481197613d83530f2e191470845c594b6363c393881d0d2e290229ace1b1c3227a41858e1705fa36242d786d91c1a1e5c13d8d0907570d9c2d792132aa21c9c48a887713ed0a7600e829d0b0e5f9cbfd8c2d2f46244429a8c42853b17143f1801d0016170cc328913122a454c43b83ab0cba5894488829d0ebd19762c197a30e02509c32e8d9119ce50641c98d6087571f8c2e2801d0cd20eac5bb422b901e0db4c3088ab0f6e1eec11543abb0ca24548aa891322a60dcc1a588630e721aac6238c45181a2ffca0c986130b6308c3d6876d05360eac4c488012e56326415f46ab8696619448a891322a62e9c3228b6328322ea2334c7e330ca2454319c877003a19b22e2c01d0fc6136c2e28b7730ca244c8a9801d0c66311c62194192cb2308c606828313c118cec32891510ee244c8a9801d175224441ab801d0c6650fcb2c830f28865cfc6a14633803a2e922e2c4db16ee6194489915306e60d2c2e28c4718863114a0c87b12cb21fc46118c0d0eda1dd414d8aa5187a0afcb85972b0216183615c81ef00511716c32891522aa21dc48991530b8a388c712967d124203e43b68aa505f236d22e2d15510ee50642e2943f061e052c07c8ba712421db45528b628b8b0d2c71086451b61160e3d38c2c8a6b0c1460e44db8d86619226ccc450c123072261c65d089d12ee092916a860714e45618ac52f562b042b48302893f23f4ab1432b81aa4ff432a85c106a220441b9958306562b0454992b303da5844c13978b2f5d081e06a87032a9e4ff41c088130ec21da4562833503e656641034491824a1ef48b5429d86e60d44bd18791286a5b8cb7596c70e921d2c2b4829d053e200440480b310a2154432d842727ce4944161445186ae1e44a1a829b2d8d09ee1a9837905365154b9582bf2c22583c15c88e304f510fe3cb97528093236cc328002803b012400e843f2b065f12220c30b164d10fe00e839b860e604a18ac38115961bfa181c78110721c1c0bd42cf86a6560213ec84f042f4f8c0f98207ab4a1bfa0f0d5170e2a19644c440c3801e0034061827c82b30d340c5937e82870d340c5934a803b050c024800b003a000c16785830b56172448a8877042d052614d9266803b081c0a180491026160c1a587e30b561724489891511fa21dc47b81592dc2244426b93fd0f5a07840a495630242049437f801d15b507865729561163d05660b3858300921f8c2d585c9122a455443b891311be1704181920d02b21dbc0f093fd0dd61c0c45384311286120c48e8941078a17842a68b188607160c2e4891522aa21dc228849f12860c0c56a41598b0616ac2e4891522aa078417c8158840f050c024800b040e059c167c0032dc2160c2d585c9122a45544f84207828601242c1800b0006034418a85ab0b92244c48a887711ee455429a946d2ac22bbc2e0898b012602745728eaf1fda3ab425f950309b5050e10382cf02860e5e5af839185ea2bea195c35310261e44a1a97ab0d8e28620a1c1670ee2002c024814306ea0cac26b84c327f90cae00580490286160c00185ab0b9224548aa832b05ea2c345848d3d15a50cae56d8b711a7a2db20a1c35302850b3e10382cf0de50c560018add13ca2d22167c167001601241038003069a170c16785c127fa262c049809d208a154c3fc8ac10d8e209a167c5830b56172448a915510ee31b416794cf0f990b3e5ad8b571a7a2b62103c04910260c548b183150092002c1038391000631ec5bd832b059e10fc1cb4391840e5f5215ed15510ee57320c5c81306a656040f5837b053658440c6818b124a2554ac882bd0dfd081e0b38049062a0d4c0a187e306f6002c10393fd09860352103c04906a6050c2c185ab0b9224548aa829b1026560cac089e1040e0afc3b683912872183440d439197ba0c3458643158092002c18a81670006) (q (ReplayFast.packedGroup 6 0x2492179c329065e0a7c5374233886208ca0aec9f902b90bbe35782791469053e2c88a3a820b053c47d8104857b124ca26429d86f647c49e487bf1081088625f8220853316c44774285820a23ec19f4277897e39c2119c5b12939089e41f883d25ce1954a8b87e70a325342108c3571341083e1b585b509065be441b83c300061eb42a28530840f165427e4205869228aa0dac9252aa9064e0c983d683671c1c17741b18b221acc058956128222ae20c9c9fd0cae472412e4133885a1944212412b867604aa011c359004504ae2d980d880774ff410387e6803b00ec02696e1026600ec0268911003a5fec9fe87ad02561f8c2d59865024a244c47e916b173904ae00e812b16c500ee00e812b00762d8c1788b768077059c00e8ba7003a2b840058003003a0134095813316c604942d597e730ca244c47e85c1032637143d6850f0982558c1ba87ed122a455443b82a92cfa541c49080f90c321db43bf82c312a6230401d82f5027a02cc6538fcd1f6615348ef4193803a04ac0c94133825600740d881b505d604cc6d041b182ce0056095801d001600540d98002802b081402685c1003a04ac00581b1002a262c6e287ad000616acc328913122a23f443b820f09860c0c195420f984612ec61e4205803a002c00197e709b506ce0d981b5826635b20d9c9e50409055e04a8a7082570134ac1839b02ae059c026801d001604acac181b3036a083c621830b1859083eac1800312e6245443b820f228e5a6c07c830b0a69083e0da95831ba20c34644420b8a7203549fe87070faa249442888f0836b204c1ab958109ae4ff435087db124a1c64478862f2bc906ce095804d2b06170400e800b036206d40d9420585fa30b20dad5830b0e06d4c32891510ee160c18585ea836b3624aae85ad1c0506c6026801d0016170c4c58553012641140d88c1d020630f20d8c0ff0202361a0c5c3c7079221320bbc29b03160d4c15e412b82565f520a4c7cb2b22256432c829b06f6204c6dd412bafce0074005800330ca2454095829b15c20d2ca1c8ba682570134ac197e7001600740019865122a21dc2f581b509b1013600e8ba9009a0074005800316c6030e2d7836b0f7a0c742ae954c809b04ac02688110292169c1ae80c302ee09cc14c417782ee00741028157803a2dda061c04d003a04ac0bb814906ba169c408946f294e0de4107829b2b021a740ab82b30416030c1088333046a2cec0d89674841f0a7418587de8293083c1138177009a2044095801d06f208cc1ab829b2b0209cc0a4875f2ff61a5455d8a12846700741198587036706cc6164233b0ca244c48a915310ee160c17e83671b1651046c2422782ee0134095801d0016089c11989112ff66194489891522a621dc13b87b1075245f46e442779ba2310cb4d8e0e846708cc2c38c2d18860bfc60e4233b0ca0c6c8cf8582844f373c1858e1c841f05dc095801d001638546e68a7f0ed6380a0bbc16700160074095804d02ee083c11397a3002a2e8cc328913122a454c43b9419074a308c6d58d27284e00f46b0877119dd089e005801d025605dc10785af044e08cc2ae8587063a308a119c01d30ca244c8a994191b621ec48be8232844f36bc70e89871881083e70a81671b5a0dac53f94450dda380a0bbc7e3009a04ac0b38351102200740bb801530ca245443b820f04e61e441429434841f00543364177907600745d198651226454c5d287b122fa2e6a0a4d7230f3a1a7415f820f22b1013600e85af001601342ae85851c320524be8847d2f925f9c2c28c7b05fa363a0a4c04d02ce5f9a026c01d0256002c0019865122624548a99155283205dc113804d16da36cc0a48da0809b007413b801d30ca244c8a9891522aa0bcc1d2800b0b8603840a48cfb1a66013400e8d6d06023222179c5af1b9e387c1b3833d2296484c509896705fa38743d6876d09d6362a113c16702ef002c00e812b000661944899153283224548aa817704ee089c6d081491b5d09de32e8dd2844f455443b8227074a03840a48c2d0b0634cc67d829b22c60d4c00082bc844f373c62082fb06160bf41d589671c3a362c685876d04f505de005801d0256000cc32891322a6506448a915510ee05dc6118db31b5e55144859507074a029c67786a70bce349a0bbc01d0256002c0018ba706e60074c32891522aa244c8a98ba3074a03840bb8633069619145ff892d181905dec32891502ee0d2c14d82770ee250e46064177b0ca245443b891322a616bc2f5844f09b25574690827f044d05261b385f72f361c8ca22412b803a05240bb812b0b0a38945e494ab1c46059c6ea845105e636d2228c01d029205dc0958bc902ce375463d86688293052409585810afe05dc00e84512dc652ac0b38dc688a305dc095816708a22ccc185980e88a305dc0a48167003a002c095800308a212942ad879d294d156e2ad82ff2a9204946b0455b9b1a0bac6d844a58aba156c6d085ed240d11460bb801d08a20c2c63d87de88a331ec25241498016007409585851c325f242ae855b02ee11446e981491c420bf46c7955908fb36cc18ed419024a0c720a4c2ff2a92363c0928c7b1b6504ae00e8149025605dc2288dd505fa3644b138e72829305dc095801d029211f4b1387e314261ec41838cae88fb17140a4431b93aa284c3d887de829316bc407801d0016) (ReplayFast.packedGroup 6 0x1e1c2e0811f02ce25fc260883b097607cc1a283090b5a172448a887728862efc5b382f716050c265d98bb528362eaa0f9caed05f22b6a04dc0d50e060d2c409829b06de27849f1809b03e625fc37f83c30611130e25689a484fb19541c0827c8983204c8f387d3135e10dc1ba879f2dce032a25dcb2715aa2c7ca0d8b28892320ec5928b6d17b22bac5d881e7068e0da440681410b5a1724489960b12290e860f086a106dd0c26007972c8513007406a85c11b8a0a240c795170d3e17c43e38381102636ec19781672dd60e84a1a86eb28e606ec30286bd0922170c001826506121e5cbc393990586138c2738809100a047457c83e1024a4244879862120d911f65ec8aeb2aae2ef2184c83b0b5661941648919128e0c2424c87370cc6295c23e8b0c89234c4cad5447d95a63fdc581430996020bd45b242c997b22bac36c8bbc851300742e185c11b8a03541c096eb0742089c144429d95c62bbc575894515a908a65d58bbd163e25145e0422787025bac06a86050b8237141c687c723da059c1a5892f0bc21c0c4bf97470f2a02cc4c2855130420dd4c2292bf061106360748049031a170c0b783550452089c02181ed870203549fe95170caa07b442742278b8605bc114828b29f20d542e0838101aa4ff4a8b86550d42213c9b2800b0b4a089c868422984520a742d585c302de00ec5c28b83003a1614ae7957b0b9203e42488b7a84530a742d585c302de00ec1148c7b2ffe172448a9155170a2c5c5c196c516f50a7600189e304532d7c57d82f71705063607485c1045201240c68b5e84531f2c14e418d809203a40c6828d15f608a41378b808453067c16481bb21450636ac18b5f2b0606ec49787950b8605bc114847d031a1b3c52a87c488fb3174ad18afa845324bc2e1816f050e1e54114960c81d303a4024847c894b056c9aa447d897611f425284bb003a5b4c1b684c11076235c57544c182ce12ee5c384a512222dec2c084c0894b129425d8b850b0a13061b694450dfa2de225dcb87094b059c23e836d15c61bf441d944489432bac57780e115a91246983827688fb059c57841198b7e046440b843523cd113e2bd96c2886721dc8aa84331c6600f468f44338b0e0d2436c881f1a361ac4718422ba2aa21dc1a495452cfa207c05380f90d4e28220bacd15297633c2074c04901d201340ba85871396161c5c396d317b61bc424c9149122a21dcb698bdb04564cac595422b84d600f439a8a2f178505d611585ad0b0e2e1c1a58b0f0b922f8448a864502e908ae1b686fd0b0e51120bac2f516e503a60268049045603a4b698b7881d32edc21e836d0b5e203c2c38141288a61842e486f50df2245443b915501d21a2c4d88bb5163a0d2439386d92a8a59f440e86b7015203ec3ad890711e6228c219938281d3161c1b694450df21bd4c30871d0f6e2ed407485af0b0e172448a9155288a203c0a083490e4e20740ba893a84572edc1b685870a4e5112074c36d101e079c1a28587028225cca2298610e4e244c48a891f0dea1ef435b88a510ee05d411580e90295112e0018973122a1e945e044138b5e1b621e1c3c327f90f268c380e0874b4d5408580f525d90e166278499189108fe2d1823e866316bc2d68c4c847f1e74b9184c508ca46ca01dc8e1007508f60f5930a823316fc3cb8541082613144de833111121ffa06fc23d047e05cc06f404982320124225411982320124134c30b16b10466134804902310ce62d784cc82330ce41c2830b17662c9c5eb8119093246421c2c03b06162ecc59380fd17bd0d963d8954c86734cac00e43378b8624442a9911684d30124134830b0086000c2d5838306ca2f742c2833d242609b4c1f426986165f041b28bdd17662c9c2c285ad140d052624c8bb48093007402485a302925b8c5964149809209a400e83c926560d9413883830b860cdc1c288af22a60e942f28b5c81df12645db404984d203bc2c28149165a0124588868b05e26194597891519ca09ea024c5852f8603842e7896d153601220a4c58506ca217cbe188b511b661948a4868b163903be5ad8269003a1c745a1833917c203bc0a485a081df00741b282712f820e1445a88db08fa2bbc24880030b9a6194250844f01dd1246b6480ef22922ed223ed7c1070a22d446d88b110ee2ca401e8b8b12e62f04228c0f9078f000c3cb96e8867316bca2b80d912f60cecbe088db15de1a2c524957b178109a61348383078e0de42288bd916ae2cfc408958305360d5c3c88273009a1a64a7c8b250d4e0ce408c88b32d95114600e83830b862af4ac1840d16862d6c5f0847d2ab203bc228447d90761146a2286fd17690f1e13483c717b20f245ab43c7878e1682227d579172d0f26551801c878f00741c185c3157909a6134830715e909a6be295830b0a0d941348b5d02ab0554a22426986ca560c19e85851536000c2d5986512262454909915322aa09a44b3876d04f62caca148b1c87871f6c3ea878706e90eae95985ef23250ea62c997c286eb11bc8fa83b513e90cfe1259678839b0cfc0e681e31f290cfe85a81cb1f9d0ccec2e8fbc8657013c1de420bab96614206fc05f0fa2037a0aec5b3092100ee105835701aa0574383803a86530a6cc01868d2d02193c4c4431d913225e218dc79d2de90c0e0f8918e85ff11bc23883b7086e00a217dc6c50dae))) (q (ReplayFast.packedGroup 6 0xe61f082a9002a0df4b5d812f0242046c0b382310a36149422d845700724dc40f9813f81de16bc41d85c9122a046443b8499164a2ef401e8aea80730f84213807f2d0e4e4c01c80ef0b5e20ec2e48917023221cc24c813f177a04045754039a11a448c88d903b0fe600e214ad6bb0b4620442df851b0ab210dc11f8113091509f624c8b6c82eb0aa400a800b1022046c2d189ed0696059c2df843d06fa170c246817504fa12e41f0831b1052521c3cd87890d8a115422f846302f615f40f0863907a212f4245802b0d163d142e690f3204e3d0c883811900c211fc1e685ad2706231c2c092e284fb0aa400a837d02ea5aec00588110b460d2c28d8455105505d62e182a9002a12e41f080e50016204408d85a313da16fc21e868b02ea521c362845f08c6056c15990f3202641b413e863907a200dc89591071a5a54aa13eca8f23b2132c29941758b860aa400a84b906361234408811b13da0d2c0b3837d083610742e6891510ee09dc0a1c38b0492295a08cc91510ee244c8a9850b023216040a1803d02e909debfc80eb81d609dc0808aa1198509de075814b068a319462d94bb18d103ae5fb80eb17e5089e12c918b2312195c4a741c983925c2210bc3ad03c2487c237843514da5c2437092550bde188c089810b130a2554b2441fda04e404c89b90b3059a025c02f86490353223c0d441fb876204ca0f9d0ff2042403c30d911e83c307bc985400b855200542e180030016063e0ac816e831713148e0417789320c2457140ef81de2f6a0acc37d13b60c444989715091505562f985ef0fd50536bf482c28287312ca5d8c24823338a4626803d1a310436b8782b72de903a633e87430e92037e9e6817a8137295c46495dd2e3d023e3c38e2a80935b4c00e404386ae586a00ac015165a0124047801501be013404d8aa306962d1459f8b430b0a03a4588804302ce000c56b9865018624543228b2e81d32a8c5a1858501c20d1c4b6885911b6059c56b814b30ca114407440df803a01240478015013618142e0811f000616ac6e287c70f5a48340b39473167e2b5c5978b4312e6049436c8913122a2ce447e91550b3a143c07084bd162238bc38a409b81be013406f834b0136059c3458b4516822b5c41d8973021a0d9448a829b061e21dca1c9443168635fc59c409b81360d2c588800302ce2b5c41d8973068a043448a829b10ee50e401e814b1686053459c409b8696026c4088167008616fc1b98b4516222b5c41d85af068a04342e4829b122a113c43b91e702a9037e00e85c10b86047c04d80030b56059c06f81190b0a6194489891511fa21dc47b915502863fdc0bb95452cfa541c49080a701f21a9c3b688a10315050e1a583731826056460882f9028630220acc4bf04ee07cc07c8159181104662e0811f06960dcc6ad8c150b0e25cc48a88f702320be469781438536050cb08879f03c2270a08ccd572d1a0be43b681431a5d037e0018b3f16862c4441d875d30c9026e0218b3f16862c443738b36811f023c00a8049165a170c00e80df069600ec2e0920d0e0e4ff41c08119109e31b404d418b9a560bd4638409b8b82483438181670136085a08cc167008609f45a181191682506c59c41199826303c5fc89911821037e497818f0d9a089a047c01500922cb402696d31686023c00180df02ce1614c32891522aa21dc56b967d124203e43b68aa50219023eb6980df06e616fc0b38b430b0a010c1a5808f01d2125401891e72b8e0dbc086cb41021a2cba047c58506622fe460b8c13068e52ec26a872718123044353829b0b3a1314227857d011e00c206fd6d301be000c0b3818f168616141a59865122a455456b8ff70c8a24843b6822b1ab2030c69540dfada6037c5a140e99672104c5a240df9536059c0c7811901be16b42c285c9122a21dc0748bf92aae337a074c5850b5a172448a8877068e03a40aad443167103a65f282f51811037e6078bb708263532024c01500922cc2054c5bf23cd00560748049002a0f2441d8ad9003a4cac5ad868b0b56619436c891512322d4443b915511a259f4aa289212a0e03e4053876d0d4e5c841ce83ad169e2d2c21c83c507ee021457b401582aa17040748049002a12445898b4915b22d6400e811f16b6506c5a880a916ae02b63738b4e8153047c5ad8b1315b20d1441d8813169e16b42e4891510ee4554c2c967d103e133405381fd01f21a9c3b697212be2066c1da83b70872424464f908c802b05542e080e900920f24589883b16922b644ca801503ce0d1430294731b8a050408f8003168e03543d68b5b0b5625cc1b481250dd6203448989151096225c47e887722aa0a5c14a851330b2541c05480ad03f61ab435b818b01bd0556074849116ba20ec1b68154899b616c4908bfa89830fb487f449181d201241e4c16716910f0e01393971f1d0e862a387c285ef3dfc09c8f748513271cb7e41f3824a1ed428741edaa8a541c0538a6a831b0d145df8bd70792510a074c0e9031a07cc0218289069631b40f6429d95de2b54571887b15d507ce0f9801c84fb4ff406a8703135e1b3432a834b0b820e041c5897f098107ce9fe85c1023e059c144834b1026035437581f30742545c34f971123ce58f425d8c510696099414e822909220c243d5803c83e703540b3834b013658f49fe865506960a24381827d0fa6) (q (ReplayFast.packedGroup 6 0x100c07586610d4e037a057c2a9002a055c02e824301ca038c002850506fa170c2a98f47015e0c444dc40af80ba0014282815b02c6170c2a98f4702ae0aa400a824f01aa090c1be816f069609fc0578335025204fc2d1882b14ce0cda02ec05d003902ee52b93a719f101760ab80050a0a0aa400a837d0b86017406a93fd048a1c3c4278355069605ba02ec157000a1414154801500ba059c1aa8147087a0df42e1828f03ea07a4995957b0192573c2a982b91e8e409c8099091045a4c6c04b80350db64a1c05d8189226901760ab8005055200541be85c3019605942b9857500ba049c0b7414b868a161c0a5412785360d2c1238a5880bb0aa400a85c302de09fc02e8911024e029c0fe821781de030c13e8b6483fb17340fdc1fb1229049e2e197870d4e03ac246921f150903ae2e68913122a454c8aa80eb0b0a207ca83830f068e300ca1f8c0481d71734489915317c250645b8405d8a0a1f942e1855302ea04fc8369027226e089c8dd911700ba42cc25c83fb09e643cc33d912a819708dc065812d0536055c154801506fa170c0b7834b04fe0ca438480eb27ea4af415c836f057e13c47a340eb86fa0a6c45e8127025a167448881e112aa044c3d7937f0dc2000417f8247091a295c07540cb800a1414ad28ac90fca08dc0ab82a9002a08c42e1816f069609fc0659821026a01dc0fe80050a0a170c0b7834b02ae0aa400a827f046e608409a80772d9a2b24ad280cb261a24442ab8217091a106c2e68a570233244c8a98118846f055c0028505055200542e18553046e04b47a391630536409c2e1816f06960ca41b787092e5a091c89582451f9a5cd485991332026089c2fe4237800a14142e1855302ae0aa400a87e503175694564823102de0d2c13f80cb031608be03b81fc844f170c1f08a813109072628285c304ad05d628285c30aa608fa0abc22902ae056c154801501ca001428281752b1e4d54062801c82eb0d540e485c30aa605d483641c986fa08dc06a417581c603944ae904506aa013409b85a52db23f320abc22902ce0014154801506fa170c0ab86ff02ca05d44948c7b009a0aa400a86a92dca5a54006825f2312563c48884d306aa10f4abd81c9032e118452890311eea3ecc1178f8c82eb0df428286ff02ea05942b483550b86154c83691070a1244dc3f291cb0536531412e88bd035a06ac159895d2bf505d68dd822704b9055e00285050b860aa400a822902ce05d42a98a7904ee055a0bac35506fa24a463d800b0d525b3c45e825902ea097a13bc16706224c647e681dd307d095e2ab823fa0da441c2849136839315cc28285c303920cbc12c825f2dca01b48c491932be6155cb2641c98392577cb6383b5151507262b981c9151647d427b93f4845308a4bea4237a7fa094c387884e84530d2c1549645002907ee8aa8877107600ac2504191865e0a6c18a418d949225cc1c285cc8317271cb964177862205ba08ccaf928322c3a086c34b137e0dbc56440eb913e01f601c9439161900e65fa8bf117da1b9c5f1400b865e2b2a002c00b000a0aa4431801480575514c2c8b28800b1f8c001868b00160aa400a803900fa001407180e5005604645428091055200547e1815b26aa419c49881131b7900ae154801501ca038c1a5816706fa04a4409948113c604343868253049e27244df819101d6432c02394dd2159001603e85bf087a002c1a582a9002a0df42e196bb02ee001401880910d262a148f38fc32236408421b8057091600ac0c583b7046e148c33b90e9224643fc30a83a70c8e4a720bbc2a9002a0df4b5d800b00fa00e40b3817727fa1494075911682ef1a2c094c12901d705dc5ec8bbd17ae506c575407d8072002c1a581670d160aa400a837d0b86123407580e301ca12e408c8129102652044f1870d04a6471412789c9137e06442e184b9091a011c03e841b083a596a094c0470b9a245443b9155094212ec23e8339061210cc01e82750dda08a208cc53f2e1e062c0fd410d84ae57b4ae040eb8072002c1a58167055200542e180eb09720016262837d2d7604a409785bf0a7e0434b7a818b0ade22f43c5817b127a0012075c37d2d7604bca6d868b0b860634075948127fa1c3425c83df135e471c1f0860f075e10f488390b321e6221c46391a927aa0e9c848803327263f32075c48d204e1734075823f22561a4c202910702324dc42409132847f078c0ec8fcd272642420c6c12f29b612342e185590a4a4e7420d93fd01d6173448a91550942295c0dc97cf0c162f740c68b2681d7173448a887718a203aa0f9c437091505d6add885c8237331466086e718c5011e5868b0311162b4a01cc00b06961a2c2d18175007220a4a43879b0f121b140bd815b008e07cc54783d108561b24b5e404780161a2c0ba80390552005440885a3069620a40ad879b290e1b143c4817b0b7e038c072823f023627b40b385c30ab20f4409f8277082a10849b4853b0aee11b4023977a84ef16fc15480150072038c072823f1022046c0b382a9002a168c1a5882913da20441be838b0492090c19a82b51356288413b423f90221df411f41fb821600a201cc5a313da20441a582a9002a0df42e189111052521c3cd86c5056600e414a81f3950a445a01cc639055200541be96bb025e0d2c0b383d1007256b49b8968104c60cbc38481fb2e59) (ReplayFast.packedGroup 6 0x11e1548015000e218cbea4007800e0aa400a80d50e1e0df400295d92b06204c551804706aa059c18880bf01360a3c12282a4813700149fe82a9002a0df4aec80d5126e0ba43d68c8f2b06204c0c880b32c76026a05fc37d01c6039412989be81674ff437f95ab238e3e3a04dc0030b5617fc04d85c9122623f4ab1812515f1011e0028c8f000616ac9fe82a9002a0df4aec80d5126e0ba43ca87ad0b82170c628816f0ee20d2c1c580b3049e092c2e486ff14ae244c090849f0135001e00285c3055200541be8007008e01c614d837d06aa264c02ec8bd1185011e14d892d02de0d2c1c588bd118605d415f8001024d00263fe82c2800f0014154801506fa001c1aa815902ce0c44001800903d20324ae795bb0572041c112956b1262099435380b900e206bc07b88c904c607f43758735017d002600383110b4a059c154801502b20d540028aa306fa0a3c03e9715008e032c400800900ba097a065c1552bbe0cbc14f962104bd011e154801500fa059c147800506fa08c43ca8785008e1fdc3fe80cb05b207ba065c25d04b219344a7407d86aa038c072895d0511011e1548015000a1e540cb80470f0a1db40b3828f00060d541be813f02ca15d403e80cb035e263c15b80af94a20bda03ec28f0552005412c88c90c7607f404d80f92551011e0b3828f06aa58b409a80ae800f0aa400a85c3000e1dc40b74009865e0c9408d4007800a2a8c154801506fa170c0b7834b071601f4003816302b609241218047001202cc67c82b90286200c09785510006106c06f41438ff635e2097c5c31006151c0a94009800a0aa400a837d0f2a1fdc3fe80090a6e08fc00140098696266c1ed8335056a33e2003c07d0b8605bc1a5800515460aa400a837d000e0594b5d85690006063448a800900ba046c197826301ee06e4006919b274e0b0a08dd8032bbd01763268c93282a4d8438888030836105471540098eda0172003c07d0b8605bc1a58005055200541be8007001205d4197826301ee01dc0dc400982be0aa400a837d016601f42e1816f06960e2c0028aa319260aa400a824b046250548c483e102362b24b7383b10a0a151c23784050011046e9108aa680133f34859910703962332003c07d055200541be85c302de0d2c1c5800515461fdc3fe800703160df4097800904c603dc0dc40098ffa1fdc3c28795065e07c44a7972d2e6a5c2432892d500121042003c0050ffa1e143ca82a9002a0df41a58aa30c9a324c0039415131e0adc6bc932d083e1064237409b823632d203ec2a9002a0df42e1816f06960e2c0028aa300fa0394124804711924e4c0a1407d855200541be85c302de0d2c0028aa303c20594b5d85a9013620049b081552bbe01f414f8a7281370014551876d000631442e4805d122901f6154801504c60cbc04d807d03fa227a0f0c5c302de0d2c00282a9002a0df40f08809100214948e38ac92e5a0cbc14f962104c50786154801506fa170c0b7834b071600140f091c70482201c10b8ac9007e5cb210bc7950b86085c2a382b70122054e25c8a8502a507860028aa303c201ac9c988c9008d078600287950eda057c2e1816f15460aa400a8a57044e48842fa81fd007207843dc94d70896319a0f0c37d091607841168547100e14bc29584670851089e1be8ac9044e08b652b85c303fa12e47e19117223608b429184c1125508b63ca834b0716091410b82b7027a40ea113c3b10a8e10a42978806842f22f419a83a10061011e02381fda47e2c220bad72b2e5903de34094150ca6098a05fcb6d01860bc46f640afaf8a2bea02ed1550b5601740618b71162a0b2448584a080bb45546288be10866616c60240058552005402e800501ee02bc00e82810b860a0c0b7835518f66084282954f0fca5f94ac7837d04620c4405f8931018a05d42ab809103dd05d6140835530420c44498837d095a0eb40ba8a8b02c9031605f8311050254543c3873f018905d61d684ad05020d54c108c7b02be4c34b6681190e86109a057c01d0b860aa400a805d01ee0a0c0b7954f000a08c418881750b860aa400a805d01ee0a0c0b78311000a14142a98f4706aa0a0405741758a0a170c2a9816f0fca05d4b26815b2b4a07ba0bad319011201bc0ba41ef842e59320e4d0cb2186407207bc01d04520d5402e82a9002a03dc00285050b860c440e48c7b0aa63d1c057c9d703de0a6c1aa970b015d072600285050552005402e954f0fca08a42e181fd2fca06242ab819321a209dc0e441fd8552005402e8005045203dc282954f0fca07f210bcd7902a208bc4ae41fd8a0a170c2a9831103fa056cb5e964c83fb170c2828a790aa60c441be827702ea04fc037964c831312b42bc878709862c1209acac9263204d403b8f8e82af418428490f8827f5b9419781ef134e25a2094cc7b02dd04661be835506225bfc35498211262335401f8262821b16ac075c5ff02321722065c06d27265b9496c863a818b05444d3863b2d2e271a057c95d2df9017600e82a9002a017407280af0196563c25280c4819702bc2e180cb02de055c154801500ba090c07280e3000a14141be834b1e8e04344df906d0226393a065c5c302de0aa400a837d02ae0174121834b2b7609fc0578911049e0354124800502b64d5452c893102261ebc06580df842e39aa065c5050fca170c2ab848d0836))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc1a88ae52f6e5e5a05ec01d004602f443b89150b9a0324b6980ee81930254bea40bda99e0254011830117ed02560a480c9027e0054011804d028607e404a800516262d6c05e84e08293008c0268ad102870254002814902862c4a0a4c095000a2d5c09f80c90cf22d3a0a1c095000a2d5c09f80c90706008c02680150e262d6c5a785850ed504fe04a80050237008c5ae40c9812a00141e4409585fa059c04a40bb854e24c204ac30115f5005604a8587019216bcaad8014812b02ec04a8ad68177059c04a801505fa2cc204ac0c9002a02542d7883b0b92244c48a915310ee50a4a678ae2812b059c04a80c9002a02ec4ba8877299e0bf456e40bb85fa02ea04ac13f019216bc00a814302921a2c08d85c90b0a02545c280fd1651046e08d813e8293050cc32858502360bf45c241439226454ca1482fd16f104fe0a480c906da0054011813f073225d443b94cf028505260b3802301920db400a813f073225ec46d82fd16f227bc5c04143907627cc575413f8dfa149a070c2fd186d032600a80c901c204be2c280230672556c578411b80462b4402640c981920384011801517c22bc441d8049299e2f6c43b891522922eda070c1670193005401182fd170d02562c28bb48047046c011954f0029008e002811b16ae038404a811b015a04bc1ac8023003a03242e081e906fe204c9fe80d52f5e1da449b824f0f650256097801d1552025408d8268812b025408d8b48825f005408dc2fd023602542e09473023f0bac5af411b860a0bf404a8b8281c35f5404ac0952f0a038204ac13f000a02540978b57015b2c4c0568b5a812b1704154812f0b86046c08f96e11316025425b8093037d046e0709785025e050c30281672b06000c08d89e515aa2b8c3738aee8287050c5938bdd17ae1b9c5d9414382ce05240a1974d30ce0532070c0e1027f27b400e40e1802a038430281672b0604fc00140e182a604bc00a81550d16059c0a180e1053a2b5a070d4cf2e9a21fc593896f01c105564f2860902ce2bb20a9c015025e05265ec816715de0524480414d920a522a0a1caeb2e9a2f5a097c167025e553cac186050006005409fc9e50f9904be024954f002a04bc09ac30515d904beaa7801502820d044f280030d164874a678859025e2dbc1498b4117ba2c9c1b4880d063d04be182801482534ed4bd74127a6562c5a08dc2eb16d9046636b86c5135d044e442810381fe040c6184111871a4ff2086c5650905042e1bb9494820f1634b4640f78d9a130a075c0c1047903a62da86f681cb0f144a640df81622c52065c79301a9031641d8af115d62b8c57687b1016502fe29386fd0d4502ee1518b308167126437684dc8137126c5a7408d972a075c0469094807f13b401f407d947a431c0ee8fbe808f5c9c11a4039868a080cc2c400b9c561c42003cf9b03c642fa002c01d055200540028771000e170cabe4005803a170c1548015000a001c005803910c604a43cb807d10c605dc0658931008d01f62ce84c902160e9401f8500808f1674431879706fa011c0b289290ae20532023c37d0f2e218c0bb95a5008e4e6c01f95e5074a00a403b96b504c5011e1be859d02de0d54ac781110d5256ec0af8501018a04642bb874508d500e600582a9002a001c00285c310c604a42ce879706fa05bc08883110d5201f416196ef273600e201fd39b09de0b0a01cd71b0a01002e00e803902ce0a3c00282a9002a001c01c83112d9231ec088879706fa28fcb68804712620cbc0059695015d00e62e1816f0452026c00280070f2e0aa400a85c30696608405f89310196000c2d5803f0b8237148f686ff067e56ac06a838d017624dc2ff81fd00720ed465b82e90b9619dc2a689150456328201fc2a9002a001400385c3017e032c3cb822906966084059809b01ca0a7c06f803f0be20ed40aa95d32f6a394ca56403f865e24c41be803f2f0e1b848c985f904c61fac40088030a9a540206fc0df000500fe197893106fa15cc21a8cd502f600fc07b826326c22002072d5df02360554ae940df814e16ac0fd883b0b91032e3cb837d0b7e15044de83a5006224c40f991e6817f1e5c1db890d02265b9c2a684b924a902ce1a5837d05365c2c55282bf2e56183204dc911000f001c00e407187d64402023ca3f12c2277a003c2a9002a001c441800510c62a8caa7837d2faa0564188800300e201f4b8a804701224c7434480bf0f2a065c464810c808f0aa400a8005000e218c44180472faa0c4403e971500e2056400183552a9e0df42e1809b006215442f08197077e02cc67c82412b7626fc07481af28f902ce2e185510166357ca02964c81370aa400a8005000e218c44180472faa0c4403e971500e205641aa954f06fa1a2425680bf0f2a1e14382874f01361e1c52b8c9d048206bc4df409b8552005400280072a9e218cbea815900e2026c00140bf86aa20044ef8155032e577caf2829f0e0a5a5c3f5409b8b562a8c0754047855200540038883000a011c1aa80e50122170c06582a9002a00140038883008e0d540728551062201c455180032a9e0df406f80bb234e026c6c080be81cb062490d8785053e5b1a04dc5c3095a154404d85e10cfa30ac63a95c9129e1e14aef40df821a000a065c2a9002a001c43185c3031d02fe5b080c3173102ce63e80c31945026e2e18551300d) (q (ReplayFast.packedGroup 6 0x54c0bb8167007604bc07181f7028600f443a88fd02ba000c2de82f901c905264aa8a2d00510086118816f00ba560c4f0802080e35f7c03882031f6d042612c830304b900860108301060a0422010c149027d006e0109691037a006a0a4c30d029108de222921726760552089c2371351040e0898103183108f656e8b7b28362e1211bc6df009e455a111d035044640f211ad0cd129642f2111c3e52065043e0878222845f065473340218042428a116c01502ea09b408d422b8b2602c40fe418384ea060a114c5b70a8a2ab2113d0711fa604dc8244225860e0c346f5418f8db6063a10bc69f08e1080e1f48fc4831f0ebc93a405780ae11e49bb818e80e30fd4038418f87d6063a100c40b266907ee0fd8a4d0c3e11d20ffc307061a0bd46d140c38186477a0fec6af18b234f20fdca4d03f60fc41f18fb883f73ebc1f590de83f30f5ca16865707b1057e0af8b81060e2c220f9c5991451057e0b5815e83e34bbc03c93212b2107be86b97ad21a9079685290ef0476407a0f0cfc91f2208ec7b541b986ce2c820c0c54f09562ab20adc15b04bd01760ba818102360c340df82f501ca01740bb41af836203ba02ec37106960a6c02e82be830309fc0c0940f032a0a0c0dc814302be06bc358801d06a21a620dcc181029a09fca079407032a412c157913e830306040b3812e8303078400e828302be09fc0a181b9273600040c082650d620d1ca83896312d6454c44a820103fe5e0405381e502b20dbc237847302ee12344af86eb01de5d0ca4880e283c309940c0834b03720a0c0af827f028620aca3781592d4604ba0dcd52303020a0c13f82650236057c0a18167025e5a8c0ac81b91546075618680e4837351fc00694030c5e0004b6081b902b602ba0dcc37114da07544a7826306de06e20eac5ef2de506fe0a683010235002e8e6800a835f29d4a47815902861acc0af419b82ee065e175814c8327057c00e86af02b103f607e80ee832303941858014831f11e40b1418d8d5e178a0c5c3f10315001600284a683170014a864177800a2daa0bac0051679058e00284a282bf00145e74159800a2e820aac0050951054e0028bba829b00145aa414b800a35c20a4c0051b35050e0028b22827f001463b4135800a3232097c00515d1046e0028b068213001466540ef800a2eba072c00517a1038e0028bd4819300145c840c581c6255205ecadf017a2b82061c54927cd02f62478ae2817744cc8e591368167253c12f409b902a205c0bd40498d0e012450089c10d124ff406a87f725624d7c0b5809b15ea2cd45a18b3f165e2cc42c780b2813728040b5809b2f8a0bd45af409b8d121a1c02493fd02d61fdc06a92b126be05a44e0809b16122bfc586844d15f502ce1b182ee81371a246458cbd1972026c5f640ad84de09b45c0409b93822bfc34380491a7a25bc42d885f15e90126024804c812b16644d1404d86fe4fea024c7c1292500ae314868c80470ccc011911107e243aa011c3f5303900760028bd2802b2dfc002c005018a01241a488190b0e02f42d780ad003a025400a80231626013436c8b510b3a026c00185c90e4e2454353887722aa171c015814b099a2d6405380f90eda52ecb908b47076e02eca6d409b803a031405e85af00921b645a88023009a02b458983491032161c04d801501920a0c04a850512e61c9c48a86a710ee45545a7802b029627dc26680a701f21db4af897211696064c0cd80e48093032404d801d00922d6a056c0c90136287c00a409b818a032404d8819003a2d5c0a680ac813700745ad80c901865e8c2cf8811017a16bc0628587003a2d5c5ac94bb168e172448988df0166000c26294db0b7e15f404d80ef169d02ce00e87b101662d3a061c0c5018602f42d7801d0db22d42061c0c50b0e02f42d7801d002a008c2e48913122a454c43b88f7009a032408d812f0d16030c084412f8b0e02f42d785c9122a21dc00e8b13007a2d4208dcd991b3a36540ea9442821345d4084876d020e3592062c01d012a2b6205ec11b003b04bc2d7955d025e16bc05e80c5026a025409f85850686172448a9155103a1db40a18003003a13142ce81490a8213e41808be706d655343d697a4829316bc09f85850b9224548aa88b9012a0bac6134143818a04d4097813f0b0a16bc2e4891322a60254a0c8ada827f02543aa412f818a02540978142826b02f4062813f0292279409a414d802a1a2c13f834d0e1625ca0a4c587029a0524011974d17bd05362c38143029316bcaad414380462f8209fc09506022b4a09ac469000503866308134818b02f407085af018a0324aae97a3012a20ec34d40c581c216bcaae80c481df035c21780ee818b02f406497a301c216bc2cf8811012a20ec2e4804912262bac46f80c5000613142df94db0afa2b8c06b842f093203be3768486818b025401180c481c3038401180c91202012407740e1817a0254011813f00460254070413faf460c1462a410990221b7409a40bd812a02f462881090b5e172448a8877299e025457280bd012a0424429830117e904d61bb81e9069a179c19a80c701820a8449889490051042605e80230fad02f605e85af012a0424aae87cc821302f42d7955d027e005406481350212000a09ac095026904fe4f28095019204fc2c0830117dd04fe00e8095017a16bc2d185c9122a) (ReplayFast.packedGroup 6 0x142489440bf817e057a0a5c2610af9014631a805123920fec1fe801524c6177403dc65f00f605f20a1d51115b102fe05f85270de22d1209fd1630c0d04d6a5c91ce8047008c2168078825b127403c411b8b32005208ac00123be4f8422991e681ff0f1403c402182d6008207ec5430029004e009816902ce0642009c01302d6043a042c08500f101c6215807100f102862be80a102c9038e21381fb00f1036ec088078803b0e7c03c40158042064412095830042005407180db037e004c120955902a603f43b68791003a162c116915c81fb008400a80e301b605d40df824104f603f40a140db837e090414d801306aa0ddc45e88c32e5606fc120801306aa0a6c15f800101b6277c0968a6281cb144c2b0851081c312fc14c40d9826221b4a6d40c98eea597203cc07916ea05ac06440a78daa0d3a03cc30715f901ce2a584fe809715acc3f404790321c7402380e5205a05ac0b08396808f01cc053859900961b2c35f88e30da61b4410680470b7605a41bc809301a201e434487470cfa546c90085dd10a208bc3fe977d2efe32fc41495fd064a157a03cc073009605a410680a70d961afc47188070a9e151403c409d96f629145a44079800620043b68093012202747ba807915be2d2c5228b8c80f3021408d40738042083403c404b8096512c1c9969e809701cc02591aa80e701cc07f80e10f1a0364191835111ca0a1a039c073009716640254073a8de521c0b780472356521c039874f01b20c9435285730bb60452097c30116910456143832506420c8c403812f04920452097c263238e059208dcad31606291457b407381fe0364a3780470d061d3433e817b00e60a1c0b7894f0b324d7c35287fd0ae61772039c6830cfa03fc0bd80d9008e521cc138283070e15b43fe87f700e60cbc35240ff8f02199c2b5882481b351bcbb6816f008e1d442cc935f23561ff43fb832306420c9416f815b00e5011e40c871d01b20394023867d0e86224407f407980f20c1c180814a80f304d417e813e808f0364023804ba8de004a023c8190e3a0364072873f2eda011ca55816e808f206438e80d901ca1cfcbb686d30da2046c106807902de04bc02585a706ba011c44886572db2109a097c8190e3a0364072873f2eda1b2c35f88e30aa205bc448865902620b8208dc8190e3a0364072811b0d961afc4718806823751bc06c801281df082cad040d980f216649b380d90e761ff49af40d98a96153c03c8229289640b438e80d90f46529c9af8093032a4cbc077882d10d203440488f651fd63f949f28fe681df152c2a780d90f464d7cbee807901dd036606c811b0e7e523ca258286823701e4114854f0f021e34997854b289640b416b875910ba1b44bee83c315fa03be04881fa80f3206438e811b01ca176c39e946f10321c7408d80e5095e512c258965110d216648d583212d5e03bc3c683b9286a1d04097932f27f24c842db807902c904be049809d0445046e07787810f1a036439e946f2d5e1d043a288112eda046c2cc84af289612c48d5965107720c8c1908869029a04bc62e8234825f1514097414da65e4fe4a6d412f8ba21fe416e82df10ba1a7c27a411b8e7a51bc3a280ffaeda05ba077c73d01c351bcc13935f02dd03663c68d7c814f152c0d240778e6244e202ec3bd28d20eea01cc8b70c62074c2728435077900860b3801382360754120816f002604bcac1839301c6057c0ae8021003a00e402e897528ae05d46b9814d01fe178c35380e10325017643b85032e96053201cc39302be560c071801d0692164c0ae805d28ae25d443b9155103a1db413d9427029900860098273037d004e01c8021003a004c03b805d2ed901de01c807702be050c00a9583014e038a009c03900420074ac180e302ba01dc0af812f02860d1400980d90029004eac180e30dde0db413581e7101e0de41a281412f46054c637944302b221d40098897114a1f3c18b4021807201dc0af8143025e00840ba958301c605748ca94568043050c03b815f0d6204bc01c8021029a05bc12385e28043050c03b815f00721ac409783450042038c077890b12c625ac8a9889528820c640c1811a807305dc0cb817700720d841b18369002a0174b7540a78cf203ba01cc17700ee057c0978143068a05040ce80e310260e040cf81591546007440685932f861ac400a834b2dd60354132805d0462079c01c80a70756565c21a86a12f0e0cd40a9829110fa555a0cfc07702be050c0d7812e833b01dc0af8143025e067400e816f06e62a8c0ac96eb18de01720cec6b11216224c2f1896302b203e4080915302a650641e3407782de04bc0ce87ad048206fc1b98863041a2a6c12391f127920074001967d00ee06dc2c988792d1e23e43b6879722da054a0cec19d02ea218c0df419d8286090c071836d03ce0dcc0ae880f025e0d140a0811b04ce067c0bb8203106e07f44ba8977033a21dc4258855052258dc16d8003024245ac0a997a3003a08fc0df42038486080c071424781f204044c18152847f19944c1419f84ce079c0ae819f047d090eac1824182ee0bd408d423f83fa080e37e80ee83fb0db418e883683ef5d148c38820837b01d49ad419b8b2607f2072c0e5002a0bc40bb415d8b6a03ba051c0a30669011e1ae94ef15a22df402340e581ca0072094c129066903960af819b1222))) (q (ReplayFast.packedGroup 6 0x9c457a4099812209fa00bc399135a00c4262831d062215f400b83bd0656003404c4399a4020ee42f483bb0bde54f40384397803a438a0eac1d502d50e4e18e8311144d0e3e177846d0ae60bea13fc27f071e3eb40cb8fb6871f09fc0d781d321b90e365488692871742bc893823b20450e2634986fb06e222021c3c19d225502661888099001e2aba0f3c1e702bd0e160b5815f09262de21b9c62b23610db6262836c86e318941748802853b5f3c9694015853a0052130c261002909f613e801486df46b400a4293852600520a5c14b00290a161428014820b041400a422d845a00520dac1b500290906120801480e701cc00a409981320052121c24300290db69ac801486cb26dc00a407b80f6005201cc03900290d8e1c4801486c346bc00a435da6ae0052103c20700290d6e54e8014814f029c00a404b8096005202ec05d0029044e08980148187030c00a4359956600520c5c18b002906060c08014831f063c00a4049809200521abcaad0029025604a8014809b013400a420f841e00520d9c1b3002903ce079801486a326cc00a434f93a200521a6c9c100290d2e2ea8014804b009400a4347a92600521a2ca3100290d0e2ef80148683286c00a433f8dbe005219cc97100290cde8ab8014866b60e400a4333aea20052198d55300290cbeaaa8014865322b400a4327a8960052192d26300290c8e93a8014863f46dc00a431d8b6e005218dc53d00290c662a58014862f152400a43158a8a0052188c59500290c262a78014860b16e400a43038b760052180c4af00290bfe255801485f7177400a42f98bb2005217bc5d700290bd62cd801485df165c00a41efa17607cc7cf40e981d2005203bc1ef00ee2f1488d42ed8ba6005210bc0150cb2165c49c821702f50b7e97f91bb04b90b6e390801485af11dc32181fa859b00542cb864d256238ac38a400b802a165c326800a816302c456e42c9860e2de20abc1570e62057a152c2a500290afe2ed8014825b04b40b540db8852036a15ccc811416398215ac01500e2123412142b395ce00520b6c16d00290ac639290d8855f03fc82e42a7a736421a129cf9f035e42f2102d223040908367ec911d035e442a0fec22f144907ee10681fa833712fc3a9412d825a057a074cfcd136607cc89540ab84da094a030c34928f625ac4a388d912c6237c8a986af101a16440a0843109261bb42da819b22fa03a4a148a89289a23b4399848301560674283806101ba21c40fe42a58bb6038a0b5c01502d62ddc1838afe85472ecc3d88bb6854344acc359106853f11040108b1682ef0e040bb40df81be2b6a14ec2f106162d945008bb2852701ac1494299a56e1b9214bc0ff22010a0e87982831f9901d603a80e2852b219cb6d8ac90dfd052e2ca854909de137c27697ea8147028c0a5416982d2005213cc0ad04f2057a149c59501162b2429e8a2684fb1934349868f282a0ba413e4289860a3062129c25321d10a162ed89b713660a0e0cf910684231924108406780ce0f3a13fd0e31f7a067c87c4237846e42f213ec3d9009a4b5a13bc1d31fb109d61858bb2837b1d5c0de80e284c70cac27380178bde098c00b91ce84e7418c0e9905884df50b4997940522f509b61368197035e3eca136cfbb03a64382135d32f285a2102134d0ed03e64492051c0a30af9099ea5c928884c717c41da843a8417082c41e426187fa4f6c02e83dc84bf44ac0ca911684b343cc88b81d31f99039607f80e484af08bcade42439f9a090c0db912a84a73f0c0cf90fe80ef1cbc03b424788a6139a121d0ff0bb6441a094c35f025109062a79552847f102c204965a846f3e7c0cf90ba846b433485d819d217908c619092d0845f12c400a414f86ce053a0c1c72f0305055e0ab9114845b0df42dd9606836b06d438182b0845301bc44d4223810e4bcc101421180c60b444ad420da486058a0a8c1512335054e00683be8233028407341058a9e2a7204ec11916ee5ee40828003041a134c1ae8357013a2b7208cc105000604641ae835706b62b745a48285162d046600a83811341041608296e115b9041600a921d16be04142cc84d30fda08449fe87610232054a108cb7727fa005490e8b5f020a166426987ed0ec208440a9c1530f361dea108c7610fb200544118a7d10a2237458b815f18de2cc2082c17d16920414001921d05da2d7a082c0150b3220a41ad8b170b720c8441e94a715ba05f45a48825020a0bb40588b5f05f62dda106c76d0ef21dd45a4817d1709082e193883e8133165404c40398b6e00e4a1d40ad95f602b4598408787c2021a102c3e10ce1080e1f0867482c70f840b1415587c205520fec3e1079907ee1f083ca80f30fe403c4083810601e20fcc66f00f107ce1f9807883cf125c03c41d5891e01e20e9c3f100f106fe1f780788103020403c41b787da01e20d7c3eb00f106961f48078833f0f9c03c419d87ca01e20cbc3e300f106561fa8078832719ac03c414d829a44020a4c3790291015e1f5805683230fbc11b418b991e07e20c1c033031505160ed81448057194c015417f8a562a0a0bec1f3002905de108801482eb40b400a416f8b2608120b3c00d071d058699a986b00450576313832a807316542db817f098a455c32d84fb239e003401c415b8912158c2424159a51a13144444153a356265c412414da0d2) (q (ReplayFast.packedGroup 6 0x8406a873b0162487408740a181420c1434280e7836a03ba050c0ed01fa0c14012954f102605a49fe83810206059417b97892c06045ca3c80a101ce01a40574103820608bc010874f0e06012c0a4819b031e27fc087419b845e0524182802527fa05fc07680fd00421d3c3818813009605e4ad281eb059e181a0bcc305102610ec1054149845e1d64010954f050d03be01080ee820708bc3ac80212a9e0a1c0b4822f0eb2082410c8215064e03b407e874f0e0e1c0c18280251026012c9fe8381253e04d43b486e92f5e05ec95f95770199028e17b80a281db0084076921d01df012c08740ed845e008418282fb27fa0bd41a283390e9e1c1c012804b01de000cae595a102220e7419293e700e256dc98e959d0292007c08b82c302f2066c08180ed2081066e0cd830b05fa365a0bcc02102f20c2c17e8c1e82f30a24619404b845e0024344804b060a0d1464781b306b203bc1a740b1ab964794ad0404b869e002411780b106060d64198804b29aa1a2414e414f86060d62058c22f016205e40ce82f50042090435381fd041e09941b1816b04e62d7c0a78b7284e7011c13982650692551443b88b12bb60e42120c179045e067417a80210162011c10782412c262dc2120c04700420904139c2f1170909061178179033a02c417a8021041e09ccb38420f84ae2b720bcc2a90d120024117830306620d64984865b0f5102c60b48047004202c42d08b84816302c40108179045e0c0c1ac820f0482095e1788ada84830bc45b3810104e65812107c00906060cc40b5822f06b200845af8add16f60d24a21887510fe454c46f896f04de083c37586fd04ae0a04598420f8b6a10c41b58009045e0bec2bf804b106e083c3d684472eae0d0a058c24102d6008406f82f101610aa63448009100d09061818240853b201c3e780ee82df0c440b742738eda0d3a133d107070e43ca058c0b1162d010e004826700860a720c3c187055907560ea827284ef443c89181af1fbd09ce108826f80422de2108c383025d081e0b48ae2840300241ab41ef80420e14183816b1602124c0af4187898e1d8410340638c7a19cc91b806282730c0c0b24009857e07bc18a8309027261ac00480aa827300241848315063208040719883030e04e409d821123a205a48cd4201862a080418480090101084e83381bf20e107be1848090825f0b245804009857e084c18480090122044a004c021062a000c0b4830906324a9c9f08009073a07bc183812e84c71934957426189a2119a109c31506320c240a94211aef63dc40df8f72841b0e7c82f420b85ee15f20f7cafb15a6066c58141c38636008c17f81c2839b0a2ca7c81ee83870c6c1d241b7886a10dc0bd83d50051067618e80fd05f5065e05c833481070a3c4f5828c810302040418197037e4422040d0e90102446a01fc021007d061e195827303e6065482b403f830e0c6c18b986b062e0afc01f80910155061e15f803f062e024418c831b01c6181c087837905364594a419674829760fc1868307170504de0428b00807f008415f83190c0e0c6401f810e826b0c14105403f807e13bc276829b05820c5c0488321026a044e09b83ad022606bc7e94137a23643fc0db8fc2826b0c6c18b916524f650141724113834a0eb201fc319007e052c303403f863213b408984ef007e048c109939f28aa043a091c2c30c0d00fe18c803e82270c6418b86930c4e1a443269097007f00fc3034083a1d243840d290f48103067487f405d9f4e1cbc7e14035875e0c8a016c02d006a0832016c02d006a09dc88e4035857e44c2016c05d006a020c04091c921ee044c0e691c9216a4494c41927b20de4504031888d23ba048c18e8517063604dc23393e1208e4054849934f005a183c2f78187239e0aa45be4123a24a620c837815309de04dc8234113a1ee017401a808330d6475c00698010152114c16d405d806a020c87b800f935a0c74131805d001e00348e7880b0bde0ee4272811281073d2478586271335020601a8fb11f9e189c32880812a7a0ef2040c2ef0c4e398cc3591d7063a00341df831b0152114c17d403581023ec47e38083063635ec041831b27c23e2430b85231efa14848a08517062a0c742828e630cc6119c7b491c9006a3e540e18063111a47740c382a901ba3f5c950813481bb1fbc0914083a2ca3e5415f81531f820c642768fd713fa3db4c41927b265e3df48a08fd505a21fbc11d847b1b7209bc6a840818102065415f911c810309840408083032a444c06e831d1e764724858821104c6017481f800f001a04dc40582f923c641aa131c2631091084618e8505032a444c79d808505de114c180857d0a5a057c2949141032641ac10881370eb640fc948912e81bb45948588641280a26b44fe932f20d61184812912d202208ec04b80dc82a747441eb85ef02a509a68e883d700325f5a130c1950cc609a415f90e680df01bc022826087870f0c0488fca878744140cf813d21e2057482143bb87421c421d6d109032a3eea084c3770211094e12990c48353445c7e681af220d048e3ad821081bb037409181a881bb05cc423886f01b90eae8cd87f4874f2474ac843a59f9a44ac0f990f28743564402692e6873f416c0cb9066844f01fcbbd8195044d0986666826086573de47bb81bf1ef508d6a7c828b046907be0f790cc84e3) (ReplayFast.packedGroup 6 0x1760ff800b00020bfc3038225008201b452580fd0112009c32c805d25ae4acc4b2807680bb181c17f800b000207fc020806d149603f404480270cb2089402e832f26e2473403b405d8c0e0bfc005800103fe01040368a4b01fa02240138659044a62cc386898526de00ac02e80d281130a6c146828f04960934122835305ba19543f0406d844a181c036828d051e02248b18e5908ee3992044ce5b22c501b60368089038e01f47ce802b019d022623b87291f3501b67d281d103be07147c58fd100563e5a020c307061a376a013cf8f27e6006a005c00b06064c4c010804102ca0de40138009021d0106048830306b60104005931301224c641d8932d06460084000806d002e1b541438c5d039101b604884210082002c98c83b1265a0d8421a80212b2e0a3413c87170132057a012c00900490146025867f0d0a023a011c2ef05f5002e02082ef01220674005809100820c0c1be8023004208b40b2806b261a4c649c983b108de0d842bd805100da1e1c0d688c880db0a3c0f4821b05a62322028c421071d008e18180910046002c034939304922322013c0470121002e01380450002002c0208091263a0224b5e8417075e09740358705126e02cc001805100da0b8a059c2ef0339014612e800300a201b6084962080a3055c0a6402780420104013846f0c3a08b2013c00b00a201b40349393004d026e84d8477214101b6028825d0462002c01394032a3a0df4301405181220004020800b08460024028860700da4b649c982c30c7618ac53782f32fb50146020806d11360d8496c9393012200040058423007e0024128825500a215ec161862b2606043a028c0090c0d002e02080650015010617f809080170104005805104ba0b6432983770165014630e83610ae6008c04840418122188c545802388420d6a005c705126e002a000c00100460ff402340238002008c0208051047e0c7c2b9835a80a30bfc177819d2375008e11480010046010404d804100020d6c03d8cf88047008c00082ff05de0f6c1ff840901820142047c2ef02f6023c34640c182da067469f4051800210241ff86510046010417f82ef00a205ec71586c1051e030403d835a81830f6c00d405188120ffc17f86230669008e00082ff00a2008c3288409032d008e11480510082000417f8023013703f404d40a987460ae2028c401008200041ff82ef05fe031c06083fd075e1164028809ba376596a028c31d2e2e0f4c04d88308083000402082ff05de19441ff862902f610d4715951d06c101060008041081603f48dd8a568083069c17f802300a20ebc1d88f8f27325454a29835a8003000402091c92fb2295a020c00123920244b2d4025807e1552000c00130d6194418e80a90c5200940168693005a0102054c691019a1a3a012c00123ae003400c986b015254641ae846f004a06dc3128021067e054409140a987b6472400d4001800261ac18e80f68003100408880010cae040c05481190c6a4f849cc837481534cbc18e81150251000609480ef08a604440008333015200844fe802d23920a341be808281df044417780ef025218d49f09399007e514c17d4129880204668e4965a81df0bbc22b8119006203ba08cc401239254848474111880247247c741038c5a26d207bd2c1019a4b12077c009007e14742aa40ed9f0e422c0eb81d91f4103360048330817b00241a540a1884a09fa04cd0cb0562435203fc11b1331005e00b830b04dd005e5d9807f028e005c04c804b001200b4050839906060cc2050cbb3005a053a04cc04b001200b405040178096002401682db06c60e640ea8099017a005c9918806817b00b48eb83db27ae0eaa04cc04b001200b404c40a182c2026203fcbb302d2012c004802d06060cc41ac8c3b073202f41cb8c48808f0c0c1ad4039896a00b6117830101da01fc042816b01ee1d1c3a6802d0072011c0818b0d23be4e8c35c8cc8807302840668301045e03dca7480d5057e00c40778039066d03be331800330d6061c1e182a301fe0a8201cc30302b200e432780ee814308bc18080f702ba040c06680ed00fe0284142833f0ca24b4a081c0cd045e008417c80ed010a01fc57d82fd15ee1ddc05040cd860208bc07b816901da01fc9008103019a466c8ec8284820704f407640cd845e03b403f80f70e8e00b415f8169060205ac819819f089240d47f480cd23b103de15f822f01da01fc074822f060203b401882bf00fe1234007824281db03b41b240ef82625d9a076c22f0121039e004880281470c6c1c940178046005c03840a1857e03a4c35828280a71a4c0e14041812200240748009071200ee9eb8282804b002419a401f8142035439d95bf07024ff40b4801f00420c140128813045e00ec1ef817f05aa010407b86cb0c5a1b3c1af80a30845010618280e68077028406a873b0e0e1c0cadf838127fa007c0108305004a553c409822f02ca580c01d817b135e1d9c05889bb037a0bdcace81188077035439d95bf07024ff40b4954f060a204c365862d0d9e4f8c094921d262606f200fc0a1060a0094025822f00a603f406a93fd2b7e00ec088873b06e603bc0da80f70c5a18bc07182c301aa1c0c0b480412a2603c400f8178816311941e04053860a08bc17d80a1004a03b406a80530e0e1cec05840ed868a08bc19c80a129d60c14012804b05f6)))) (q (q (ReplayFast.packedGroup 6 0x43a007c26705560002006c38b03ca07cc0f0400b82be09e413880ac800b03a401d80018122593415f964d000a000433181130016003c7e181bf1f66198c0898009001a15549f085050a423f7c8e491cf2cb63e6495080dd1fb9003e00281f3032a43a493d9123001e54ec890400f832a07cc874800d27c242340ed80090aaa14148e480dd2159003616d83d68017000433181132c9a00142f7800b03e60654874934f044d002e33181130cb6197c32b85fb00623f0c7ed8f991fbe06fc3928fb300163f7430987ef00c6006c8ef965a801717bc2fd800909da52e43d085550772046c1b784570a390006b268005001e3f0c7e9800b0ca20004136803f2401002e007800b03aa3f0a005c00f1fa659347e1800b04da4a9c057400bac9a00240078fd30d263f0c00691d730d6005c16382db1ede11ec7ed873b08de054405740019f8617ec329864d0ca2193c0008f991fb63eec13b82d108ee1424005400f82760012003c1a904b2001c12f8fcc800f61ac18e82db05f60bbc9004005a0da001415f9066800b001482d800f000e41b2007c011000a416c0079071032a06947bf905f00de41b2007c011000a416c763934d001e3dfc0d7905e8023001482d8011003e00ac82f81af00ca3dfa015c01f0022001482d848d001b475cc35800d05b6600200fc011000a416c8388195034a3dfc9a4905e8023001482d8007008d00160088005073a12340e9820d07b63dfa008c01f1efe0014017840920be00cc83a800900220e74246802b08f2406401b905503064dbc83940378e86093c166402b802210f400b802b209e5c7445f88e702c500ae02d8011087a001401590510c9607ea019c05b002210f416b402f803e3dfc0088019087a00141ce848d06b6028419a813302ce0c1403d8a8704c6414480c9075047611ec59b81c105be5454827401f8022001421080468023007c0028011084241b2008c091003d001624682130022007c0198011003e41c482f81ef0e3a005c002847708f23fbc83a9019005e41541279312802300dc0088004806f12341098019087a41c41ce8fef08de0d8401b9217032200bc2b98437117622fc392905506b621ac47390752a3e0c5c0b1905102e6010402a80432032025c05a884301f6051c8cd902a808701a403a4041a6b6417c23c939120310046838873120aa1c9483a872b20e61c742468213043a004421e801902d26114a8f935b257e414482f90190c96017c23c81fa8067102c8364005806641c430e9019000a08a482f4033891a084c8388f7f003e00cc21e922726760552017c7310321007e7bf803303a60e74246816b088641cc83680fd03de005c38e801f20e2038c30a91bb20a219040e780590445007e204873b20be11dc83a401185320342003c011075e0ff420b8415081e263421e8f7f008640ac01782ed20be016c838863f20ce0c5c76382d700ae41d480c800708ce02c47f79073126a1cac82a8155049e23ac0af8865003e021c28f8000800f105483883fd20be18fc008843d081e419c20b8f7f00b6015c80c82d720ea010c815802f0082133c003808710c2239c0aa873120aa093cbc440418aee105483883fd20be18fc008843d081e419c20b8f7f00b60b5c83a82ed05ee0c5c07e947909a241e42fd86010ec60eec83b871d0c261fbc10281548023105c7bf8043205600bc17682f707fa417c02d841520e218fc2079067062e03f476380c3209e076c30b88c52526406483a832d0afa01049f2814500220ecc38e872b03ea134437190728087103c83383fd20be10548388317009e010421e83fd20be1054838863f081e419c18b804320e61844395815511d224cc0f182028087013c1768ec708ca05a4078404181860f04827862d27ca1cac83940359a9e041a014c4530ec618c42be84e50341009e04082bf04cd002e95588cb00cd00060038047000200840058027005204bc0af827d023a56443768307170d00a60008007004e002c042827d1f91009e000800702be07e400580851f890006003800b0002009c01681a8804f001c023401985fe02ca003c00b0002006415282bf0042006c1d780190016001c013802927364e64b00821714ad00a600c800b0119009e1d7800b03121d5c053875918ba24e4153400780360024003401b8032002c00081128033008400d8027007e010c00c800900524a9c09140298036009c000800b005a02aa00cc00900521a4c0048018805300fc0058001005a009c9f080aa804f00b420a80508037002434980198042001e00581ff000e0a34147801900360ec41d78027051a0ddc9b5868d0106193c06282e0804f596c0549163273d006e0ff8007051a0a3c00c800b00020bfc05080e3115204fa00cc37705fe092c12481ad0356320c07580b902f600d41d780c706ba00a42bd8abe800f01740ff82ff001600040038027003206b40d5801b0081009e17f800b0002009c32c81ab0082009c00dc02b03ba006a020c0e3158e03b200dc1d7211500661bb8f8f0036042c12d86290c9e253a003c00b05fe001c0e3806d00ba00040ee80410396026a003c1ff0016000415980072d0247e400c800d0c0e0a6cb89980306aa045a003c06d00ba002c00082ff087a09e4003805b03c601f416b90d280db002c00082b305fe292c01392d7068203f48bf871f12ca085c00c826101c5) (q (ReplayFast.packedGroup 6 0x2bb40048f428027001c007800502d6057c578833b036200d40098b2a8023001c181800503de003c185816b02be0044a6d813102d2035c108843103722bc45ef81b1040200bc595803907a20252008c4e902d20042009c76d0651004612b800702be5a6c43a91532e6605c2007c00f00260c1c581400f800e057c002816b002229ec4b588d90b1e1abc1858019001e027c17885e3060e03e45858007000a05ac0af879700e60e7415e8b1d04f62be200cc2c5000e057c002816b002229ec4b688592e96003a009c00702be00140b5800f2d3621fc4b78a7b00230c1c586400f82d20c1c569400d85fa2d42005c35121d10016181803d06b60034002803d00220e0c005800f191e062c00c802700760104548400f80220e0c01e8005001a004c005800f000e00643498024801f001c051805280170c0c01e8023060600f400983b5000a204c123801b0052003c0054029800e00f4008800d0706001401f94f9051640ba00dc013007a0edc914801a804b001c18180db039a0dfc1354013802600f400d4019800e4cd401386932b060104548829480270034002803d00220e0c00c9405004a004c0148031006e013401dc00729f20a2c11b4037800e0c0c40982ef0c4e00fc0d094f905164f7c1294031800e0e82014c303000e00f40028019280a0094009881305de01c406d84530afa03d41d084d080270c0c40982ef02fe00dc0094025800e0064a0280050556009c3499583146d00660038005191e07c400c806b011601140128693000e00440068005007a0e0c0268234804b00440028c8f07061f740874019800a07c400c4013802601c200cc007000a323c01e869305690036002803d009e0034007c1f100350036003800f009e0014409803d05de003405e8c8f004a00a40208a9100321934973817b086a0a0c18181a10af900a618182ef004e00a400f4025801a003c0278025004e02dc00f4025800a013c020803b0033320c1d3400d800e013c349800c801f003c9fe8004801f001c0278005001e00343499583007a013c02e400f809e50b41ef8050801b013c005c03d001e0ad2002c00500160062002c00b001a2f840028169008e2bc2002c00b176e003401e80050086000c02580ff220d0016018800d007a0012005c169000e00441c1804f006201541b3815f001a015c5da8ae307522c7417e8b4f05e22d948b18091004a04dc05f871700163e9202bc0070022057cb9981e712ea25dc4be88cf10b6015c19e81a31532001c0af803d15a6455443b816f2cfa541c0f6813d0e5a0e7403c4057800e057c577833b15322c3202ac303000e0034008838302be015433c805703020a7c6bf860680af001c02a815f002219e4408800d007a015cb57878f2ebe1b1407388e30009015e995829e80ab004402a8175043d015613a801080370c0c00d400d801a004417e830b05e201545d98b6515362d3a02ac00700220bc40af8057001a19e402a932b00a204c458a4055800e015c0af80112e6625d443b82f102d2003402a813100a1015e5e1801917c20044006816915e2015ca0d8bde80af12cc0c24019802200640ba80a480330aec008400d800e000c01e8011009e006420680bf0e2e00342d9883512f2215c02b8b37040e001c095815e80af001c18180030b6600c417781e701fe120c217857d04d24432006c0070e2e02fc0018bb7168a03fc881986b22ca27f499a8153001900660278003007a015c00c8bb680af00441c1812f0606001c00185b306fa057c0f380ff2e661bb44bb897910aa215c0ad848301ae15940b281210a19013e181835b007b00f40048199002100f6185801180422de4003802100be015c5c380110006016c5c187b10b66057c376917d12ea25dc4bc887710aa215c000831716f605a456e823d007a049a000c0010242013a02fc0070042015c5c380110006016c5c187b102be2de437680ba80b70c0c00881050012000c0108b79003303fc0009405220d004600c80110262000202bc011243a001c00180110042015c0af958306f62e0c5bc806300b60bfc19c8b8500be0162031c0070606064c349826b052d017e003804703261a4c895405b80220084ac18b8316f602745c280030042016a02bc00700060044010958317060dec0af8b7900ae2dec04e8b8500b7032402c4057800e0c0c409831703261a4c13580ff03ce009c22e90fa802300840084013a7be036a008cb5f00ae000c0928013170e0e04bde8b8300120d340b4801127fa2de456e87ad055e03fc0728a371f6e23fc175813d10ee2d24b3e81751709011e18b804680af004c5c38c8f021d004e009802116be015c1ca817500b5015e0038021002600245af8b790b6a057c376805700bb00c4002c30305de0bec00082931af2091c002405b800e2de42da836b02be1bb441a897510ee2e145bd955700b305a456e4057860600241b58181170a20d44ba887702d22b74023955716f5015656d8b672aae2dc2028c0190001013e00381e701fe043428a404b86f20042023c2ff080d010e18d80d8808300241b8403faa9e0e3201dc00704f900de003811c8067046c55a402f80124b6a016c11b192d00ae18d836c8017001c0054025800e0a3200fc0091011006e1ad8000802f00d418788f4802350144fe8138800f0084003804b0295001e048802d000e000400480250262) (ReplayFast.packedGroup 4 0x6341ce800d01f200ac0808b7a80235b840068add0066004458b4013801a00845c3801302d20052009c033002500560038021001a2b74002816b02be2e14357801916f600540fb8b48802b001c00c800d0042560c5af801516620da456e8b85069200140b5815f0d5e20340098c8f01aa06ec003830327fa19543758381000600345bd84bf166200140b585910282204c1c28b792b2e4acc6dd84310b62159c070869f052222ac11c965f05f242aa00cc30300420034ac1800506b200645a48039009210fa00cc00d023d0056010800d15ba001c0268a9105d200840068347170a001400a945f003d00560268a9105d200840068b790026323c001801516f6032c00f4015800e00140b5815f0d5e20342c881410042003411988d512c60af4410839d0c6e2d22009c021001a2c5c0b48add0023001c006800502d6057c007c1b116f100361cd800f001a52ac17e8012801b003c1cd817500220032009c007001e0e6c5678175000a05ac0af8ad9162606c45a7400b800e00140b5812d003a002a008c4d3001e0044b70838102ee03cca988093002a0c2c00980092b060014068816b1fd2037c17381428027001c002816b02be2bb40d8829e8023004400181690422001c2d8800502d610c425f85890616057c009880f2e6625d443b88d32d36))) (q (ReplayFast.packedGroup 3 0x8f4002816b0b1208845a4817d0eda005a005c00d09a600840048b8302d208f4002800a801300840068059000e00140b58021001a003c5bd800902be051c080818d170a05d40499044801f001c0108011001a00140b5815f001e2e145bc806100b1003e0038021001a00140b5815f29562b3c56e800f162d002e03f800a80230084003830300260034002816b02be2e1c5c18b79086200445c2880d0b1e005400185b100320e040b48add028208ac06488ed162e2dec25e831106265d345a4835302690066003800502d600345c2815f12c634f402c4015800e00140b5800d00222e145bc8431070a057c0b48add108a) (q (ReplayFast.packedGroup 2 0x1c00880030b660034010800917061ec40058b7b105e057c5bc86ed22fa25dc4bc885510ae000418b80ba8017001c269800d004200245c18011105e00140b5815f02d22b7411e81010016003c00180fd16f2411437681b1012644cc58b817d056e0b2c38b400f804200340b48add0202004426980091706) (ReplayFast.packedGroup 1 0xe0c0c002816b004200340b48add00162dec00084c5062200440af8b7900c206c45c28b1710222444016857d1692291ca6d811e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37765 : (runProg 6 (evenMask 217) (s37765,get4 s37765 0) p37765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h28 h44 h64 h72 h76 h79 h80 h84 h103 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s37765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3100 u92 92) u128 128),Z6963,(R u1 Z3 1)⟩,⟨Z1118,Z4180,Z1118,Z1118⟩,⟨Z1848,(R Z5094 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2515 113),Z5785,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u12 Z150 12),Z3488,Z7496,(R u12 Z150 12)⟩,⟨Z1231,Z4548,Z1231,Z1231⟩,⟨Z1996,(R Z5359 u84 84),Z1996,Z1996⟩,⟨Z2662,Z6084,Z2662,Z2662⟩⟩,⟨⟨(R u12 Z472 12),Z3719,(R Z7776 u44 44),(R u12 Z472 12)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨Z2187,Z5461,Z2187,Z2187⟩,⟨Z2810,Z6536,Z2810,Z2810⟩⟩,⟨⟨Z883,(R (R Z3978 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z4855 u8 8) u72 72),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2330 45),Z5615,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2973,Z6793,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3183,(R (R Z7151 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1139,(R Z4296 u84 84),Z1139,Z1139⟩,⟨Z1864,Z5125,Z1864,Z1864⟩,⟨(R u49 Z2532 49),Z5814,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3551,Z7574,(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),(R Z4624 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2047,(R Z5380 u84 84),Z2047,Z2047⟩,⟨(R u113 Z2720 113),Z6193,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z3765,(R (R Z7816 u64 64) u128 128),Z512⟩,⟨(R u93 Z1484 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2223,Z5512,Z2223,Z2223⟩,⟨Z2843,Z6584,Z2843,Z2843⟩⟩,⟨⟨Z953,(R (R Z4004 u8 8) u72 72),Z953,Z953⟩,⟨Z1730,(R (R Z4871 u8 8) u72 72),Z1730,Z1730⟩,⟨(R u109 Z2362 109),Z5654,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z2993,Z6823,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3263,(R Z7275 u44 44),(R u65 Z63 65)⟩,⟨Z1175,Z4343,Z1175,Z1175⟩,⟨Z1931,Z5161,Z1931,Z1931⟩,⟨(R u49 Z2579 49),Z5942,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,Z3639,Z7655,Z283⟩,⟨(R Z1356 u92 92),Z4707,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2095 45),(R Z5399 u84 84),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2763,Z6280,Z2763,Z2763⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3823,(R (R Z7848 u64 64) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z4823 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2271,(R Z5551 u103 103),Z2271,Z2271⟩,⟨Z2872,(R Z6648 u44 44),Z2872,Z2872⟩⟩,⟨⟨Z992,(R (R Z4031 u8 8) u72 72),Z992,Z992⟩,⟨Z1763,(R (R Z4887 u8 8) u72 72),Z1763,Z1763⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5713,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3026,Z6858,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3353,(R Z7370 u44 44),(R u1 Z101 1)⟩,⟨Z1199,Z4448,Z1199,Z1199⟩,⟨Z1963,(R Z5318 u84 84),Z1963,Z1963⟩,⟨Z2626,Z6008,Z2626,Z2626⟩⟩,⟨⟨(R Z323 u8 8),Z3684,(R (R Z7740 u64 64) u128 128),(R Z323 u8 8)⟩,⟨(R Z1410 u92 92),(R (R Z4759 u8 8) u72 72),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2165,Z5428,Z2165,Z2165⟩,⟨Z2782,Z6432,Z2782,Z2782⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3868,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1553,(R (R Z4839 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u45 Z2302 45),Z5589,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u113 Z2921 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1008,Z4144,Z1008,Z1008⟩,⟨Z1818,(R (R Z4903 u8 8) u72 72),Z1818,Z1818⟩,⟨(R u49 Z2493 49),Z5735,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3046,Z6887,Z3046,Z3046⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3104 u92 92) u128 128),(R (R Z7000 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1124,(R Z4253 u84 84),Z1124,Z1124⟩,⟨Z1852,Z5103,Z1852,Z1852⟩,⟨(R u113 Z2519 113),(R Z5794 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3496,Z7507,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4573,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2002,(R Z5364 u84 84),Z2002,Z2002⟩,⟨Z2671,(R (R Z6100 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z492,Z3735,(R (R Z7786 u64 64) u128 128),Z492⟩,⟨(R u28 Z1431 28),(R (R (R Z4795 u8 8) u72 72) u84 84),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨Z2209,Z5475,Z2209,Z2209⟩,⟨Z2820,Z6548,Z2820,Z2820⟩⟩,⟨⟨Z908,(R (R (R Z3988 u8 8) u72 72) u84 84),Z908,Z908⟩,⟨(R u80 Z1646 80),(R (R Z4859 u8 8) u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2334 45),Z5619,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2979,Z6801,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3207 u128 128),(R (R Z7169 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1144,(R Z4304 u84 84),Z1144,Z1144⟩,⟨Z1868,Z5136,Z1868,Z1868⟩,⟨(R u113 Z2552 113),(R Z5822 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z255,Z3595,Z7606,Z255⟩,⟨Z1307,(R Z4643 u103 103),Z1307,Z1307⟩,⟨(R Z2056 u8 8),(R Z5384 u84 84),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2736,Z6220,Z2736,Z2736⟩⟩,⟨⟨(R u79 Z551 79),Z3773,(R Z7821 u44 44),(R u79 Z551 79)⟩,⟨(R u93 Z1489 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2230,(R Z5524 u103 103),Z2230,Z2230⟩,⟨Z2850,(R (R Z6599 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z962,(R (R Z4011 u8 8) u72 72),Z962,Z962⟩,⟨Z1736,(R (R Z4875 u8 8) u72 72),Z1736,Z1736⟩,⟨Z2382,(R Z5672 u103 103),Z2382,Z2382⟩,⟨Z2997,Z6839,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,(R (R Z7282 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1180,Z4356,Z1180,Z1180⟩,⟨Z1943,(R Z5165 u103 103),Z1943,Z1943⟩,⟨(R u49 Z2590 49),Z5964,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z293,Z3645,Z7663,Z293⟩,⟨Z1360,Z4720,Z1360,Z1360⟩,⟨(R u109 Z2116 109),(R Z5403 u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2770,Z6356,Z2770,Z2770⟩⟩,⟨⟨(R Z693 u16 16),Z3830,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z4827 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2279,Z5557,Z2279,Z2279⟩,⟨Z2879,Z6656,Z2879,Z2879⟩⟩,⟨⟨Z996,(R (R Z4038 u8 8) u72 72),Z996,Z996⟩,⟨Z1783,(R (R Z4891 u8 8) u72 72),Z1783,Z1783⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5717 u103 103),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3031,(R Z6865 u44 44),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3373,(R Z7377 u44 44),(R u65 Z115 65)⟩,⟨Z1203,Z4468,Z1203,Z1203⟩,⟨Z1969,(R Z5326 u84 84),Z1969,Z1969⟩,⟨Z2644,Z6024,Z2644,Z2644⟩⟩,⟨⟨(R u1 Z414 1),Z3694,(R (R Z7747 u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R u28 Z1415 28),(R (R Z4763 u8 8) u72 72),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2174,(R Z5435 u103 103),Z2174,Z2174⟩,⟨Z2786,(R (R Z6448 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z3876,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u29 Z1564 29),(R (R Z4843 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2313 109),Z5597,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u113 Z2934 113),Z6726,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u93 Z1070 93),Z4155,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R Z5078 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2500 49),Z5742,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3050,(R Z6910 u44 44),Z3050,Z3050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 (R u93 Z3141 93) 109),(R Z7017 u44 44),(R u65 Z21 65)⟩,⟨Z1131,(R Z4270 u84 84),Z1131,Z1131⟩,⟨Z1856,Z5108,Z1856,Z1856⟩,⟨(R u49 Z2523 49),Z5800,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3505,(R (R (R Z7551 u44 44) u64 64) u128 128),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1254,(R Z4592 u103 103),Z1254,Z1254⟩,⟨Z2032,(R Z5370 u84 84),Z2032,Z2032⟩,⟨(R Z2678 u84 84),Z6140,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z504,Z3756,(R Z7797 u44 44),Z504⟩,⟨(R u29 Z1470 29),(R (R Z4799 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2213 u44 44),Z5480,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z2834 u103 103),Z6564,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z929,(R (R Z3994 u8 8) u72 72),Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4863 u8 8) u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2338 45),Z5624,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z2985,(R Z6811 u44 44),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3232 u64 64),(R (R Z7237 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1148,Z4318,Z1148,Z1148⟩,⟨(R u45 Z1873 45),Z5141,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2556 113),Z5849,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z3615,(R Z7613 u44 44),Z267⟩,⟨Z1327,Z4659,Z1327,Z1327⟩,⟨Z2073,(R Z5388 u84 84),Z2073,Z2073⟩,⟨Z2749,(R (R Z6232 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u79 Z557 79),Z3795,(R (R (R Z7826 u44 44) u64 64) u128 128),(R u79 Z557 79)⟩,⟨(R u93 Z1495 93),(R (R Z4815 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2236,Z5531,Z2236,Z2236⟩,⟨Z2859,Z6612,Z2859,Z2859⟩⟩,⟨⟨Z982,(R (R (R Z4017 u8 8) u72 72) u103 103),Z982,Z982⟩,⟨Z1751,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1751,Z1751⟩,⟨(R u45 Z2393 45),Z5677,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3005,Z6843,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3328,(R (R Z7331 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1186,Z4364,Z1186,Z1186⟩,⟨Z1950,Z5176,Z1950,Z1950⟩,⟨(R u113 Z2604 113),Z5984,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3656,(R (R (R Z7672 u44 44) u64 64) u128 128),(R Z297 u72 72)⟩,⟨Z1380,Z4732,Z1380,Z1380⟩,⟨Z2133,(R Z5413 u84 84),Z2133,Z2133⟩,⟨Z2774,Z6384,Z2774,Z2774⟩⟩,⟨⟨(R u80 Z708 80),Z3847,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1530 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2290 u76 76),(R Z5563 u103 103),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z2888 u128 128),(R (R Z6672 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u28 Z1000 28),(R (R Z4043 u8 8) u72 72),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1799,(R (R Z4895 u8 8) u72 72),Z1799,Z1799⟩,⟨Z2466,Z5722,Z2466,Z2466⟩,⟨Z3035,Z6870,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3385,(R (R Z7387 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1210,Z4504,Z1210,Z1210⟩,⟨Z1974,(R Z5333 u84 84),Z1974,Z1974⟩,⟨Z2649,Z6040,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z441 65),Z3704,(R Z7752 u44 44),(R u65 Z441 65)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z4767 u8 8) u72 72),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨Z2178,(R Z5446 u103 103),Z2178,Z2178⟩,⟨Z2797,(R Z6468 u44 44),Z2797,Z2797⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3880,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2318 109),Z5603,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2952,Z6754,Z2952,Z2952⟩⟩,⟨⟨(R u93 Z1083 93),Z4163,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,(R Z5084 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2507 113),Z5751,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u28 Z3056 28),Z6946,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R (R Z7067 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1135,(R Z4277 u84 84),Z1135,Z1135⟩,⟨Z1860,Z5116,Z1860,Z1860⟩,⟨(R u49 Z2527 49),Z5805,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3540,(R (R Z7565 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1278,Z4608,Z1278,Z1278⟩,⟨Z2038,(R Z5376 u84 84),Z2038,Z2038⟩,⟨(R u113 Z2708 113),Z6160,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3761,Z7803,(R Z508 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z4803 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2218,(R Z5487 u103 103),Z2218,Z2218⟩,⟨(R Z2838 u103 103),Z6572,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z3999 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4867 u8 8) u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2358 109),Z5636,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2989,(R (R Z6817 u64 64) u128 128),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3258 u128 128),Z7267,(R u1 Z43 1)⟩,⟨Z1160,Z4333,Z1160,Z1160⟩,⟨(R u109 Z1917 109),Z5150,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2575,Z5886,Z2575,Z2575⟩⟩,⟨⟨(R Z271 u8 8),Z3620,(R (R Z7629 u64 64) u128 128),(R Z271 u8 8)⟩,⟨Z1350,Z4680,Z1350,Z1350⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5393 u84 84) u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2754,Z6256,Z2754,Z2754⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z3811,(R (R Z7836 u64 64) u128 128),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1502 29),(R (R Z4819 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2240,Z5541,Z2240,Z2240⟩,⟨(R Z2866 u64 64),(R Z6632 u44 44),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4024 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1759,(R (R Z4883 u8 8) u72 72),Z1759,Z1759⟩,⟨(R u109 Z2411 109),(R Z5684 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3012,Z6850,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3337,Z7356,(R u1 Z91 1)⟩,⟨Z1195,Z4432,Z1195,Z1195⟩,⟨Z1957,(R Z5314 u84 84),Z1957,Z1957⟩,⟨(R u113 Z2614 113),Z5996,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z316,Z3675,(R (R Z7684 u64 64) u128 128),Z316⟩,⟨Z1406,(R (R Z4755 u8 8) u72 72),Z1406,Z1406⟩,⟨(R Z2157 u44 44),Z5419,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2778,Z6416,Z2778,Z2778⟩⟩,⟨⟨(R Z722 u77 77),Z3854,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1534 93),(R (R Z4835 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2294 u76 76),Z5571,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z2892 u128 128),Z6692,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u28 Z1004 28),(R Z4125 u84 84),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z1813 u103 103),(R (R Z4899 u8 8) u72 72),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u80 Z2476 80),(R Z5728 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3042,(R (R Z6877 u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,(R (R Z7397 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1219,Z4527,Z1219,Z1219⟩,⟨Z1984,(R Z5348 u84 84),Z1984,Z1984⟩,⟨Z2653,Z6068,Z2653,Z2653⟩⟩,⟨⟨Z459,Z3710,(R Z7769 u44 44),Z459⟩,⟨(R u28 (R u12 Z1423 12) 28),(R (R (R Z4787 u8 8) u72 72) u84 84),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨Z2183,Z5454,Z2183,Z2183⟩,⟨Z2805,Z6484,Z2805,Z2805⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3884,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2323 109),Z5608,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2962,Z6771,Z2962,Z2962⟩⟩,⟨⟨Z1108,Z4171,Z1108,Z1108⟩,⟨(R Z1844 u44 44),Z5088,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2511 113),(R Z5764 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3081,Z6955,Z3081,Z3081⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3101 u92 92) u128 128),Z6967,(R u1 Z4 1)⟩,⟨Z1119,Z4183,Z1119,Z1119⟩,⟨Z1849,Z5099,Z1849,Z1849⟩,⟨(R u113 Z2516 113),(R Z5790 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u12 Z156 12),Z3489,(R (R Z7500 u64 64) u128 128),(R u12 Z156 12)⟩,⟨Z1236,Z4551,Z1236,Z1236⟩,⟨Z1998,(R Z5360 u84 84),Z1998,Z1998⟩,⟨Z2665,Z6088,Z2665,Z2665⟩⟩,⟨⟨(R u12 Z475 12),Z3722,(R Z7778 u44 44),(R u12 Z475 12)⟩,⟨(R u28 Z1428 28),(R (R (R Z4792 u8 8) u72 72) u84 84),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨Z2188,Z5462,Z2188,Z2188⟩,⟨Z2815,Z6540,Z2815,Z2815⟩⟩,⟨⟨Z894,(R (R Z3979 u8 8) u72 72),Z894,Z894⟩,⟨Z1606,(R (R Z4856 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u45 Z2331 45),Z5616,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2975,Z6794,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3202,(R Z7152 u44 44),(R u65 Z30 65)⟩,⟨Z1140,(R Z4297 u84 84),Z1140,Z1140⟩,⟨Z1865,Z5129,Z1865,Z1865⟩,⟨(R u113 Z2549 113),Z5815,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3559,(R (R Z7577 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u93 Z1293 93),(R Z4628 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2052 u8 8),(R Z5381 u84 84),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u113 Z2726 113),Z6196,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z515 12),Z3767,(R (R Z7817 u64 64) u128 128),(R u12 Z515 12)⟩,⟨(R u93 Z1485 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2224,Z5519,Z2224,Z2224⟩,⟨Z2844,Z6588,Z2844,Z2844⟩⟩,⟨⟨Z954,(R (R Z4006 u8 8) u72 72),Z954,Z954⟩,⟨Z1733,(R (R Z4872 u8 8) u72 72),Z1733,Z1733⟩,⟨(R u109 Z2363 109),Z5660,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2994,Z6824,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3317,(R Z7276 u44 44),(R u65 Z64 65)⟩,⟨Z1177,Z4344,Z1177,Z1177⟩,⟨Z1936,Z5162,Z1936,Z1936⟩,⟨(R u49 Z2587 49),(R (R Z5950 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z290,Z3641,(R (R Z7659 u64 64) u128 128),Z290⟩,⟨(R Z1357 u92 92),Z4709,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2107,(R Z5400 u84 84),Z2107,Z2107⟩,⟨Z2764,Z6284,Z2764,Z2764⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3826,(R (R Z7850 u64 64) u128 128),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z4824 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2273,Z5552,Z2273,Z2273⟩,⟨Z2873,(R (R (R Z6649 u44 44) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z993,(R (R Z4032 u8 8) u72 72),Z993,Z993⟩,⟨Z1765,(R (R Z4888 u8 8) u72 72),Z1765,Z1765⟩,⟨Z2435,Z5714,Z2435,Z2435⟩,⟨Z3028,(R (R Z6862 u64 64) u128 128),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3357,Z7371,(R u1 Z102 1)⟩,⟨Z1200,Z4458,Z1200,Z1200⟩,⟨Z1966,(R Z5320 u84 84),Z1966,Z1966⟩,⟨Z2628,Z6012,Z2628,Z2628⟩⟩,⟨⟨(R u79 Z340 79),Z3689,(R Z7741 u44 44),(R u79 Z340 79)⟩,⟨(R Z1411 u92 92),(R (R (R Z4760 u8 8) u72 72) u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2166,Z5430,Z2166,Z2166⟩,⟨Z2783,Z6436,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3873,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u29 Z1554 29),(R (R Z4840 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2303 45),(R Z5590 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u113 Z2927 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u28 Z1009 28),Z4147,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1819,(R Z5073 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2495 49),Z5736,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3047,Z6888,Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3105,(R Z7009 u44 44),(R u1 Z18 1)⟩,⟨Z1125,(R Z4254 u84 84),Z1125,Z1125⟩,⟨Z1853,Z5104,Z1853,Z1853⟩,⟨(R u113 Z2520 113),(R Z5795 u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3498,(R (R Z7511 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1251 u72 72),Z4576,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2003,(R (R Z5365 u84 84) u103 103),Z2003,Z2003⟩,⟨Z2675,Z6108,Z2675,Z2675⟩⟩,⟨⟨Z495,Z3737,(R (R Z7790 u64 64) u128 128),Z495⟩,⟨(R u28 (R u12 Z1432 12) 28),(R (R (R Z4796 u8 8) u72 72) u84 84),(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R Z2210 u44 44),Z5477,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2822,Z6552,Z2822,Z2822⟩⟩,⟨⟨Z926,(R (R Z3990 u8 8) u72 72),Z926,Z926⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R (R Z4860 u8 8) u72 72) u103 103),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u45 Z2335 45),Z5621,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2982,Z6802,Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z35,(R Z3208 u128 128),(R (R Z7187 u64 64) u128 128),Z35⟩,⟨Z1145,(R Z4308 u84 84),Z1145,Z1145⟩,⟨Z1869,Z5138,Z1869,Z1869⟩,⟨(R u113 Z2553 113),(R Z5832 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,Z3596,Z7607,Z256⟩,⟨(R u28 Z1321 28),(R Z4644 u103 103),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2067,(R Z5385 u84 84),Z2067,Z2067⟩,⟨Z2742,Z6228,Z2742,Z2742⟩⟩,⟨⟨Z554,Z3774,(R (R (R Z7822 u44 44) u64 64) u128 128),Z554⟩,⟨(R u93 Z1490 93),(R (R Z4812 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2231,Z5525,Z2231,Z2231⟩,⟨Z2852,(R (R Z6600 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z979,(R (R Z4012 u8 8) u72 72),Z979,Z979⟩,⟨Z1737,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1737,Z1737⟩,⟨(R u45 Z2383 45),Z5673,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2998,Z6840,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3323,(R (R Z7286 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1181,Z4358,Z1181,Z1181⟩,⟨Z1945,(R Z5169 u103 103),Z1945,Z1945⟩,⟨(R u49 Z2591 49),Z5968,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3649,(R (R Z7666 u64 64) u128 128),(R Z294 u72 72)⟩,⟨(R u28 Z1368 28),Z4723,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2121 109),(R Z5409 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2771,Z6364,Z2771,Z2771⟩⟩,⟨⟨(R Z694 u16 16),Z3842,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2280,Z5558,Z2280,Z2280⟩,⟨Z2882,Z6660,Z2882,Z2882⟩⟩,⟨⟨(R u28 Z997 28),(R (R Z4039 u8 8) u72 72),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1788,(R (R Z4892 u8 8) u72 72),Z1788,Z1788⟩,⟨(R (R Z2459 u16 16) u64 64),Z5718,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3032,(R Z6867 u44 44),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,(R Z7378 u44 44),(R u65 Z116 65)⟩,⟨Z1205,Z4471,Z1205,Z1205⟩,⟨Z1971,(R Z5328 u84 84),Z1971,Z1971⟩,⟨Z2645,(R (R Z6028 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z415 1),Z3696,(R Z7748 u44 44),(R u1 Z415 1)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z4764 u8 8) u72 72),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨Z2175,Z5442,Z2175,Z2175⟩,⟨Z2787,Z6456,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z3877,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1566 29),(R (R Z4844 u8 8) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2314 109),Z5598,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2942,(R Z6741 u44 44),Z2942,Z2942⟩⟩,⟨⟨(R u93 Z1076 93),Z4156,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,(R Z5079 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2502 49),Z5747,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3051,Z6911,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 (R u93 Z3147 93) 109),(R (R (R Z7021 u44 44) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1132,(R Z4273 u84 84),Z1132,Z1132⟩,⟨Z1857,Z5112,Z1857,Z1857⟩,⟨(R u49 Z2524 49),Z5801,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3506,Z7552,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1255 29),Z4595,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2033,(R Z5373 u84 84),Z2033,Z2033⟩,⟨(R Z2679 u84 84),(R Z6144 u44 44),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z505,Z3758,(R Z7798 u44 44),Z505⟩,⟨(R u29 Z1471 29),(R (R Z4800 u8 8) u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2214 u44 44),(R Z5481 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2835,(R (R Z6565 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z3996 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4864 u8 8) u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2339 45),(R Z5629 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z2986,Z6812,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3234 u64 64),(R Z7250 u44 44),(R u1 Z39 1)⟩,⟨Z1154,Z4325,Z1154,Z1154⟩,⟨Z1894,Z5145,Z1894,Z1894⟩,⟨(R u113 Z2557 113),Z5852,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3617,(R (R (R Z7617 u44 44) u64 64) u128 128),(R Z268 u8 8)⟩,⟨Z1341,Z4664,Z1341,Z1341⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5389 u84 84),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2750,Z6244,Z2750,Z2750⟩⟩,⟨⟨Z558,Z3799,(R (R (R Z7829 u44 44) u64 64) u128 128),Z558⟩,⟨(R u93 Z1497 93),(R (R Z4816 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2237,Z5533,Z2237,Z2237⟩,⟨(R Z2861 u64 64),Z6616,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4019 u8 8) u72 72) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1754,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1754,Z1754⟩,⟨(R u45 Z2394 45),Z5678,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3006,(R (R Z6847 u64 64) u128 128),Z3006,Z3006⟩⟩⟩,⟨⟨⟨Z87,Z3331,(R Z7336 u44 44),Z87⟩,⟨Z1190,Z4377,Z1190,Z1190⟩,⟨Z1951,Z5190,Z1951,Z1951⟩,⟨(R u113 Z2605 113),Z5989,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z298,Z3665,Z7674,Z298⟩,⟨Z1400,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1400,Z1400⟩,⟨Z2136,(R Z5414 u84 84),Z2136,Z2136⟩,⟨Z2775,(R (R Z6400 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u80 Z710 80),Z3848,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1531 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2291 u76 76),(R Z5564 u103 103),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2889,Z6676,Z2889,Z2889⟩⟩,⟨⟨Z1001,(R (R Z4044 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1800,(R (R Z4896 u8 8) u72 72),Z1800,Z1800⟩,⟨(R u80 Z2468 80),Z5723,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3037,(R (R Z6873 u64 64) u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,(R (R Z7391 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1212,Z4507,Z1212,Z1212⟩,⟨Z1975,(R Z5341 u84 84),Z1975,Z1975⟩,⟨Z2650,Z6052,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z446 65),Z3706,(R (R (R Z7753 u44 44) u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u28 Z1420 28),(R (R (R Z4784 u8 8) u72 72) u84 84),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2179,Z5451,Z2179,Z2179⟩,⟨Z2801,Z6472,Z2801,Z2801⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3881,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z4848 u8 8) u72 72),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2319 109),Z5604,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2957,Z6758,Z2957,Z2957⟩⟩,⟨⟨Z1091,Z4164,Z1091,Z1091⟩,⟨Z1834,(R Z5085 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2508 113),Z5752,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u28 Z3061 28),Z6947,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3179 u64 64),(R (R Z7106 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1136,(R Z4280 u84 84),Z1136,Z1136⟩,⟨Z1861,Z5117,Z1861,Z1861⟩,⟨(R u49 Z2528 49),Z5806,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3545,Z7569,(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),Z4612,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,(R Z5377 u84 84),Z2041,Z2041⟩,⟨(R u113 Z2713 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3762,(R (R Z7807 u64 64) u128 128),(R Z509 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z4804 u8 8) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2219,Z5493,Z2219,Z2219⟩,⟨(R Z2839 u103 103),(R Z6573 u44 44),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z934,(R (R Z4000 u8 8) u72 72),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2359 109),Z5644,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z2990,Z6820,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3259 u128 128),(R (R Z7271 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1167,Z4336,Z1167,Z1167⟩,⟨(R Z1920 u103 103),(R Z5157 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2576 49),Z5890,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z272,Z3632,(R Z7645 u44 44),Z272⟩,⟨Z1353,Z4684,Z1353,Z1353⟩,⟨(R Z2082 u72 72),(R (R Z5394 u84 84) u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2755,(R Z6268 u44 44),Z2755,Z2755⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z3813,(R (R Z7841 u64 64) u128 128),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1503 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2241,(R Z5543 u103 103),Z2241,Z2241⟩,⟨Z2867,(R Z6636 u44 44),Z2867,Z2867⟩⟩,⟨⟨Z988,(R (R Z4025 u8 8) u72 72),Z988,Z988⟩,⟨Z1760,(R (R Z4884 u8 8) u72 72),Z1760,Z1760⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5708,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3016,(R (R Z6855 u64 64) u128 128),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3339,(R (R Z7361 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1196,Z4433,Z1196,Z1196⟩,⟨Z1960,(R Z5315 u84 84),Z1960,Z1960⟩,⟨(R u113 Z2615 113),Z6000,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z319,Z3677,Z7733,Z319⟩,⟨(R Z1407 u92 92),(R (R Z4756 u8 8) u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2158 u44 44),Z5420,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2779,Z6420,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3857,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1535 93),(R (R Z4836 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2297 45),Z5584,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u49 Z2895 49),Z6696,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z1005,Z4130,Z1005,Z1005⟩,⟨(R Z1814 u103 103),(R (R Z4900 u8 8) u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u80 Z2479 80),(R Z5729 u103 103),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3043,(R (R Z6880 u64 64) u128 128),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,Z7489,(R u65 Z130 65)⟩,⟨(R Z1224 u8 8),Z4540,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1987,(R Z5349 u84 84),Z1987,Z1987⟩,⟨Z2654,Z6072,Z2654,Z2654⟩⟩,⟨⟨(R u12 Z460 12),Z3715,Z7770,(R u12 Z460 12)⟩,⟨(R u28 Z1424 28),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨Z2184,Z5455,Z2184,Z2184⟩,⟨Z2806,Z6488,Z2806,Z2806⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3885,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2325 109),Z5610,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2965,Z6773,Z2965,Z2965⟩⟩,⟨⟨Z1111,Z4175,Z1111,Z1111⟩,⟨Z1845,Z5089,Z1845,Z1845⟩,⟨(R u113 Z2512 113),(R Z5767 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3086,(R (R Z6958 u64 64) u128 128),Z3086,Z3086⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3102 u92 92),Z6973,(R u1 Z6 1)⟩,⟨Z1121,Z4184,Z1121,Z1121⟩,⟨Z1850,Z5101,Z1850,Z1850⟩,⟨(R u113 Z2517 113),(R Z5792 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3491,Z7503,(R u12 Z161 12)⟩,⟨Z1242,Z4556,Z1242,Z1242⟩,⟨Z2000,(R Z5362 u84 84),Z2000,Z2000⟩,⟨Z2666,Z6092,Z2666,Z2666⟩⟩,⟨⟨Z478,Z3724,(R Z7780 u44 44),Z478⟩,⟨(R u28 (R u12 Z1429 12) 28),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨Z2189,Z5463,Z2189,Z2189⟩,⟨Z2817,(R Z6541 u44 44),Z2817,Z2817⟩⟩,⟨⟨Z906,(R (R Z3980 u8 8) u72 72),Z906,Z906⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z4857 u8 8) u72 72),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),(R Z5617 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2976,(R Z6799 u44 44),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3205 u128 128),(R Z7153 u44 44),(R u65 Z31 65)⟩,⟨Z1142,(R Z4300 u84 84),Z1142,Z1142⟩,⟨Z1866,(R Z5130 u103 103),Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z5816,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3589,(R Z7590 u44 44),(R Z244 u77 77)⟩,⟨(R u93 Z1299 93),(R Z4636 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2053 u8 8),(R (R Z5382 u84 84) u103 103),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2731,(R Z6208 u44 44),Z2731,Z2731⟩⟩,⟨⟨(R u12 Z522 12),Z3769,(R Z7818 u44 44),(R u12 Z522 12)⟩,⟨(R u93 Z1486 93),(R (R Z4809 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2225,Z5521,Z2225,Z2225⟩,⟨Z2846,Z6592,Z2846,Z2846⟩⟩,⟨⟨Z959,(R (R Z4007 u8 8) u72 72),Z959,Z959⟩,⟨Z1734,(R (R Z4873 u8 8) u72 72),Z1734,Z1734⟩,⟨(R u109 Z2364 109),Z5662,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z2995,Z6825,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3318,(R (R (R Z7277 u44 44) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1178,Z4350,Z1178,Z1178⟩,⟨Z1937,Z5163,Z1937,Z1937⟩,⟨(R u49 Z2588 49),Z5956,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z291,Z3642,(R Z7660 u44 44),Z291⟩,⟨Z1358,Z4712,Z1358,Z1358⟩,⟨(R u109 Z2110 109),(R Z5401 u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2768,Z6288,Z2768,Z2768⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3827,(R (R Z7852 u64 64) u128 128),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z4825 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2274,Z5555,Z2274,Z2274⟩,⟨Z2876,(R (R (R Z6651 u44 44) u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u28 Z994 28),(R (R Z4035 u8 8) u72 72),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1770,(R (R Z4889 u8 8) u72 72),Z1770,Z1770⟩,⟨(R (R Z2456 u44 44) u64 64),Z5715,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3029,(R Z6863 u44 44),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3359,Z7372,(R u1 Z103 1)⟩,⟨Z1201,Z4460,Z1201,Z1201⟩,⟨Z1967,(R Z5324 u84 84),Z1967,Z1967⟩,⟨Z2640,Z6016,Z2640,Z2640⟩⟩,⟨⟨(R u79 Z343 79),Z3690,Z7742,(R u79 Z343 79)⟩,⟨Z1412,(R (R Z4761 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2170,Z5433,Z2170,Z2170⟩,⟨Z2784,Z6440,Z2784,Z2784⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3874,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1555 29),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2306 45),Z5591,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u113 Z2928 113),Z6714,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1042,Z4148,Z1042,Z1042⟩,⟨Z1821,(R Z5074 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2497 49),Z5737,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3048,Z6903,Z3048,Z3048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 (R u29 Z3115 29) 45),Z7010,(R u65 Z19 65)⟩,⟨Z1127,(R Z4256 u84 84),Z1127,Z1127⟩,⟨Z1854,Z5106,Z1854,Z1854⟩,⟨(R u113 Z2521 113),Z5796,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3500,(R (R Z7545 u64 64) u128 128),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4584,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2030,(R Z5368 u84 84),Z2030,Z2030⟩,⟨(R Z2676 u84 84),Z6120,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z502,Z3738,(R (R Z7793 u64 64) u128 128),Z502⟩,⟨(R u28 (R u12 Z1433 12) 28),(R (R (R Z4797 u8 8) u72 72) u84 84),(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R Z2211 u44 44),Z5478,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2828,Z6556,Z2828,Z2828⟩⟩,⟨⟨Z927,(R (R Z3991 u8 8) u72 72),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4861 u8 8) u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2336 45),Z5622,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2983,(R (R Z6805 u64 64) u128 128),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3209,Z7210,(R u1 Z36 1)⟩,⟨Z1146,(R Z4311 u84 84),Z1146,Z1146⟩,⟨Z1870,Z5139,Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R Z5837 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z264,Z3613,(R (R Z7611 u64 64) u128 128),Z264⟩,⟨(R u28 Z1322 28),(R Z4648 u103 103),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2068,(R Z5386 u84 84),Z2068,Z2068⟩,⟨Z2743,(R (R Z6229 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R u79 Z555 79),Z3793,(R Z7823 u44 44),(R u79 Z555 79)⟩,⟨(R u93 Z1492 93),(R (R Z4813 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2232,Z5526,Z2232,Z2232⟩,⟨Z2853,(R Z6604 u44 44),Z2853,Z2853⟩⟩,⟨⟨Z980,(R (R Z4015 u8 8) u72 72),Z980,Z980⟩,⟨Z1749,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1749,Z1749⟩,⟨(R u45 Z2384 45),Z5674,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z2999,(R Z6841 u44 44),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,(R (R Z7291 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1183,Z4360,Z1183,Z1183⟩,⟨Z1947,(R Z5171 u103 103),Z1947,Z1947⟩,⟨(R u113 Z2602 113),Z5976,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3651,(R Z7667 u44 44),(R Z295 u72 72)⟩,⟨(R u28 Z1369 28),Z4724,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2122 109),(R Z5411 u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2772,Z6368,Z2772,Z2772⟩⟩,⟨⟨(R Z695 u16 16),Z3843,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2282,(R Z5559 u103 103),Z2282,Z2282⟩,⟨Z2885,Z6664,Z2885,Z2885⟩⟩,⟨⟨(R u28 Z998 28),(R (R Z4040 u8 8) u72 72),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1789,(R (R Z4893 u8 8) u72 72),Z1789,Z1789⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5719,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3033,(R (R (R Z6868 u44 44) u64 64) u128 128),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3382,(R (R (R Z7382 u44 44) u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1206,Z4487,Z1206,Z1206⟩,⟨Z1972,(R Z5330 u84 84),Z1972,Z1972⟩,⟨Z2646,Z6032,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z434 65),Z3697,(R Z7749 u44 44),(R u65 Z434 65)⟩,⟨(R u28 Z1417 28),(R (R Z4765 u8 8) u72 72),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2176,Z5443,Z2176,Z2176⟩,⟨Z2795,Z6460,Z2795,Z2795⟩⟩,⟨⟨(R u80 Z819 80),Z3878,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1568 29),(R (R Z4845 u8 8) u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2315 109),Z5599,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2946,Z6743,Z2946,Z2946⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4159 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R (R Z5080 u84 84) u103 103),Z1828,Z1828⟩,⟨(R u49 Z2505 49),Z5749,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3052,(R (R Z6916 u64 64) u128 128),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 (R u93 Z3150 93) 109),Z7022,(R u65 Z23 65)⟩,⟨Z1133,(R Z4275 u84 84),Z1133,Z1133⟩,⟨Z1858,Z5113,Z1858,Z1858⟩,⟨(R u49 Z2525 49),Z5803,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3531,(R (R Z7556 u64 64) u128 128),Z194⟩,⟨(R u29 Z1266 29),Z4596,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2035,(R (R Z5374 u84 84) u103 103),Z2035,Z2035⟩,⟨(R Z2680 u84 84),Z6148,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z506 u76 76),Z3759,(R Z7801 u44 44),(R Z506 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z4801 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2215,(R Z5485 u103 103),Z2215,Z2215⟩,⟨(R Z2836 u103 103),(R (R Z6567 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z3997 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4865 u8 8) u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2356 109),(R Z5630 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2987,Z6813,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3235 u64 64),(R Z7258 u44 44),(R u1 Z41 1)⟩,⟨Z1155,Z4328,Z1155,Z1155⟩,⟨(R u109 Z1905 109),Z5146,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2558 113),Z5863,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3618,Z7618,(R Z269 u8 8)⟩,⟨Z1342,Z4668,Z1342,Z1342⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5390 u84 84) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2751,Z6248,Z2751,Z2751⟩⟩,⟨⟨(R Z562 u76 76),Z3800,(R (R (R Z7831 u44 44) u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z4817 u8 8) u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2238,(R Z5534 u103 103),Z2238,Z2238⟩,⟨(R Z2864 u64 64),Z6620,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1755,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1755,Z1755⟩,⟨(R u45 Z2396 45),Z5679,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3009,Z6848,Z3009,Z3009⟩⟩⟩,⟨⟨⟨Z88,Z3333,(R (R Z7342 u64 64) u128 128),Z88⟩,⟨Z1191,Z4412,Z1191,Z1191⟩,⟨Z1953,Z5191,Z1953,Z1953⟩,⟨(R u113 Z2612 113),Z5992,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3671,(R (R Z7677 u64 64) u128 128),(R Z299 u72 72)⟩,⟨Z1402,(R (R Z4753 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2146,(R Z5416 u84 84),Z2146,Z2146⟩,⟨Z2776,Z6404,Z2776,Z2776⟩⟩,⟨⟨(R u80 Z712 80),Z3850,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1532 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2292 u76 76),(R Z5565 u103 103),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R Z2890 u128 128),Z6680,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z1002,(R (R Z4047 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1811,(R (R Z4897 u8 8) u72 72),Z1811,Z1811⟩,⟨(R u80 Z2470 80),Z5724,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3038,Z6874,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,(R (R Z7394 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1214,Z4520,Z1214,Z1214⟩,⟨Z1976,(R Z5342 u84 84),Z1976,Z1976⟩,⟨Z2651,Z6056,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z447 65),Z3707,(R (R Z7758 u64 64) u128 128),(R u65 Z447 65)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2180,Z5452,Z2180,Z2180⟩,⟨Z2802,Z6476,Z2802,Z2802⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3882,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1583 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2320 109),Z5605,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2958,(R (R Z6763 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z1095,Z4167,Z1095,Z1095⟩,⟨Z1837,(R Z5086 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2509 113),(R Z5753 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u28 Z3067 28),Z6950,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3181 u64 64),(R (R Z7117 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1137,(R (R Z4284 u84 84) u103 103),Z1137,Z1137⟩,⟨Z1862,Z5118,Z1862,Z1862⟩,⟨(R u49 Z2530 49),Z5811,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3546,Z7570,(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),Z4616,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2042,(R Z5378 u84 84),Z2042,Z2042⟩,⟨(R u113 Z2714 113),Z6172,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z510,Z3763,(R (R Z7811 u64 64) u128 128),Z510⟩,⟨(R u29 Z1477 29),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2220,Z5507,Z2220,Z2220⟩,⟨Z2840,(R Z6576 u44 44),Z2840,Z2840⟩⟩,⟨⟨Z936,(R (R Z4002 u8 8) u72 72),Z936,Z936⟩,⟨Z1712,(R (R Z4869 u8 8) u72 72),Z1712,Z1712⟩,⟨(R u109 Z2360 109),Z5648,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2991,Z6821,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3260 u128 128),(R Z7272 u44 44),(R u1 Z45 1)⟩,⟨Z1170,(R Z4338 u103 103),Z1170,Z1170⟩,⟨Z1924,Z5158,Z1924,Z1924⟩,⟨(R u49 Z2577 49),Z5902,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z281,Z3633,(R Z7653 u44 44),Z281⟩,⟨(R Z1354 u92 92),Z4700,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2083,(R (R Z5395 u84 84) u103 103),Z2083,Z2083⟩,⟨Z2757,Z6272,Z2757,Z2757⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z3817,(R (R Z7842 u64 64) u128 128),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1504 29),(R (R Z4821 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2269,Z5547,Z2269,Z2269⟩,⟨Z2869,(R Z6640 u44 44),Z2869,Z2869⟩⟩,⟨⟨Z990,(R (R Z4027 u8 8) u72 72),Z990,Z990⟩,⟨Z1761,(R (R Z4885 u8 8) u72 72),Z1761,Z1761⟩,⟨(R u109 Z2420 109),(R Z5709 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3018,(R Z6856 u44 44),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3351,(R Z7363 u44 44),(R u1 Z99 1)⟩,⟨Z1197,Z4443,Z1197,Z1197⟩,⟨Z1961,(R Z5316 u84 84),Z1961,Z1961⟩,⟨(R u113 Z2616 113),(R Z6001 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3679,(R Z7734 u44 44),(R (R Z321 u8 8) u15 15)⟩,⟨(R Z1408 u92 92),(R (R Z4757 u8 8) u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2159 u44 44),(R Z5423 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2780,(R Z6424 u44 44),Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3861,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1536 93),(R (R Z4837 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2298 45),Z5587,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u49 Z2901 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u28 Z1006 28),Z4131,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1815,(R (R Z4901 u8 8) u72 72),Z1815,Z1815⟩,⟨(R Z2482 u128 128),(R Z5730 u103 103),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3044,(R (R Z6882 u64 64) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z139,Z3456,(R Z7494 u44 44),Z139⟩,⟨(R Z1227 u8 8),Z4543,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1989,(R Z5353 u84 84),Z1989,Z1989⟩,⟨Z2659,(R Z6076 u44 44),Z2659,Z2659⟩⟩,⟨⟨(R u12 Z470 12),Z3716,Z7771,(R u12 Z470 12)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R (R Z4789 u8 8) u72 72) u84 84),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨Z2185,(R Z5456 u103 103),Z2185,Z2185⟩,⟨Z2807,(R (R Z6492 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3886,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z4853 u8 8) u72 72),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5611,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2968,Z6774,Z2968,Z2968⟩⟩,⟨⟨Z1114,Z4176,Z1114,Z1114⟩,⟨Z1846,Z5091,Z1846,Z1846⟩,⟨(R u113 Z2513 113),Z5775,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3092,Z6959,Z3092,Z3092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3103 u92 92) u128 128),(R (R Z6981 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1122,Z4187,Z1122,Z1122⟩,⟨Z1851,Z5102,Z1851,Z1851⟩,⟨(R u113 Z2518 113),(R Z5793 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3495,Z7506,(R Z164 u8 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4560 u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2001,(R Z5363 u84 84),Z2001,Z2001⟩,⟨Z2668,Z6096,Z2668,Z2668⟩⟩,⟨⟨Z491,Z3733,(R (R (R Z7781 u44 44) u64 64) u128 128),Z491⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨Z2203,(R Z5473 u103 103),Z2203,Z2203⟩,⟨Z2818,(R Z6544 u44 44),Z2818,Z2818⟩⟩,⟨⟨Z907,(R (R (R Z3986 u8 8) u72 72) u84 84),Z907,Z907⟩,⟨(R u80 Z1640 80),(R (R Z4858 u8 8) u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2333 45),Z5618,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2978,Z6800,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3206 u128 128),(R (R (R Z7157 u44 44) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1143,(R Z4303 u84 84),Z1143,Z1143⟩,⟨Z1867,Z5135,Z1867,Z1867⟩,⟨(R u113 Z2551 113),(R Z5820 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3591,(R Z7605 u44 44),Z247⟩,⟨Z1304,(R Z4640 u103 103),Z1304,Z1304⟩,⟨(R Z2055 u8 8),(R Z5383 u84 84),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2734,Z6216,Z2734,Z2734⟩⟩,⟨⟨(R u79 Z550 79),Z3771,(R Z7819 u44 44),(R u79 Z550 79)⟩,⟨(R u93 Z1488 93),(R (R Z4810 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2229,Z5523,Z2229,Z2229⟩,⟨Z2847,Z6596,Z2847,Z2847⟩⟩,⟨⟨Z960,(R (R Z4008 u8 8) u72 72),Z960,Z960⟩,⟨Z1735,(R (R Z4874 u8 8) u72 72),Z1735,Z1735⟩,⟨(R u109 Z2365 109),Z5669,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z2996,(R (R Z6828 u64 64) u128 128),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3319,Z7278,(R u65 Z66 65)⟩,⟨Z1179,Z4354,Z1179,Z1179⟩,⟨Z1940,Z5164,Z1940,Z1940⟩,⟨(R u49 Z2589 49),Z5960,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z292,Z3644,Z7661,Z292⟩,⟨(R Z1359 u92 92),Z4716,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2115 109),(R Z5402 u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2769,(R (R Z6292 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z671,Z3829,Z671,Z671⟩,⟨(R u29 Z1509 29),(R (R Z4826 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2276,Z5556,Z2276,Z2276⟩,⟨Z2878,(R (R (R Z6652 u44 44) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z995,(R (R Z4036 u8 8) u72 72),Z995,Z995⟩,⟨Z1782,(R (R Z4890 u8 8) u72 72),Z1782,Z1782⟩,⟨(R (R Z2457 u16 16) u44 44),Z5716,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3030,(R Z6864 u44 44),Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,(R (R Z7376 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1202,Z4463,Z1202,Z1202⟩,⟨Z1968,(R Z5325 u84 84),Z1968,Z1968⟩,⟨Z2642,Z6020,Z2642,Z2642⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3691,Z7743,(R (R Z349 u72 72) u103 103)⟩,⟨(R u28 Z1414 28),(R (R Z4762 u8 8) u72 72),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2171,Z5434,Z2171,Z2171⟩,⟨Z2785,Z6444,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z3875,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u29 Z1557 29),(R (R Z4842 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2312 45),Z5595,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u113 Z2933 113),Z6719,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u29 Z1044 29),Z4152,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,(R Z5076 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2499 49),Z5740,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3049,Z6908,Z3049,Z3049⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 (R u29 Z3121 29) 45),(R (R Z7015 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1128,(R Z4266 u84 84),Z1128,Z1128⟩,⟨Z1855,(R Z5107 u103 103),Z1855,Z1855⟩,⟨Z2522,Z5799,Z2522,Z2522⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3501,(R Z7546 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4588,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2031,(R Z5369 u84 84),Z2031,Z2031⟩,⟨(R Z2677 u84 84),Z6132,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z503,Z3741,(R (R Z7796 u64 64) u128 128),Z503⟩,⟨(R u29 Z1468 29),(R (R (R Z4798 u8 8) u72 72) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2212 u44 44),Z5479,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2831,Z6560,Z2831,Z2831⟩⟩,⟨⟨Z928,(R (R Z3992 u8 8) u72 72),Z928,Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4862 u8 8) u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2337 45),Z5623,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2984,Z6806,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3211,(R Z7231 u44 44),(R u1 Z37 1)⟩,⟨Z1147,(R Z4312 u84 84),Z1147,Z1147⟩,⟨Z1871,(R Z5140 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2555 113),Z5847,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z265,Z3614,(R Z7612 u44 44),Z265⟩,⟨(R u28 Z1323 28),Z4656,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2070,(R Z5387 u84 84),Z2070,Z2070⟩,⟨Z2748,(R (R Z6231 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u79 Z556 79),Z3794,(R Z7824 u44 44),(R u79 Z556 79)⟩,⟨(R u93 Z1493 93),(R (R Z4814 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2235,Z5530,Z2235,Z2235⟩,⟨Z2856,Z6608,Z2856,Z2856⟩⟩,⟨⟨Z981,(R (R Z4016 u8 8) u72 72),Z981,Z981⟩,⟨Z1750,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1750,Z1750⟩,⟨(R u45 Z2385 45),Z5676,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3000,Z6842,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3327,(R (R Z7319 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1184,Z4362,Z1184,Z1184⟩,⟨Z1948,Z5174,Z1948,Z1948⟩,⟨(R u113 Z2603 113),Z5980,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3654,(R Z7671 u44 44),(R Z296 u72 72)⟩,⟨(R u28 Z1370 28),Z4731,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2128 109),(R Z5412 u84 84),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2773,Z6380,Z2773,Z2773⟩⟩,⟨⟨Z696,Z3845,Z696,Z696⟩,⟨(R u93 Z1529 93),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2285,(R Z5562 u103 103),Z2285,Z2285⟩,⟨(R Z2887 u128 128),Z6668,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z999,(R (R Z4042 u8 8) u72 72),Z999,Z999⟩,⟨Z1791,(R (R Z4894 u8 8) u72 72),Z1791,Z1791⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5721,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3034,Z6869,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3384,Z7383,(R u65 Z118 65)⟩,⟨Z1208,Z4500,Z1208,Z1208⟩,⟨Z1973,(R Z5331 u84 84),Z1973,Z1973⟩,⟨Z2647,Z6036,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z440 65),Z3703,(R Z7750 u44 44),(R u65 Z440 65)⟩,⟨(R u28 Z1418 28),(R (R Z4766 u8 8) u72 72),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2177,Z5445,Z2177,Z2177⟩,⟨Z2796,Z6464,Z2796,Z2796⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3879,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1580 93),(R (R Z4846 u8 8) u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2316 109),Z5601,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2947,(R (R Z6747 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4160 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R Z5081 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2506 113),Z5750,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3054,(R (R Z6931 u64 64) u128 128),Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 (R u93 Z3151 93) 109),(R (R Z7030 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1134,(R Z4276 u84 84),Z1134,Z1134⟩,⟨Z1859,Z5114,Z1859,Z1859⟩,⟨(R u49 Z2526 49),Z5804,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3536,(R (R Z7563 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u29 Z1267 29),Z4604,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2036,(R Z5375 u84 84),Z2036,Z2036⟩,⟨(R u49 Z2682 49),Z6152,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3760,(R (R (R Z7802 u44 44) u64 64) u128 128),(R Z507 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z4802 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2217,(R Z5486 u103 103),Z2217,Z2217⟩,⟨(R Z2837 u103 103),(R (R Z6568 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z3998 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4866 u8 8) u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2357 109),Z5635,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2988,Z6814,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3237,(R Z7265 u44 44),(R u1 Z42 1)⟩,⟨Z1158,Z4332,Z1158,Z1158⟩,⟨(R u109 Z1906 109),Z5147,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2574,Z5869,Z2574,Z2574⟩⟩,⟨⟨(R Z270 u8 8),Z3619,(R (R Z7622 u64 64) u128 128),(R Z270 u8 8)⟩,⟨Z1343,Z4676,Z1343,Z1343⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5391 u84 84) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2752,Z6253,Z2752,Z2752⟩⟩,⟨⟨(R u12 Z567 12),Z3810,(R (R (R Z7832 u44 44) u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u29 Z1501 29),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2239,Z5540,Z2239,Z2239⟩,⟨(R Z2865 u64 64),(R (R Z6628 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4023 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1756,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1756,Z1756⟩,⟨(R u109 Z2409 109),(R Z5680 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3011,(R Z6849 u44 44),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3335,Z7354,(R u1 Z89 1)⟩,⟨Z1193,Z4427,Z1193,Z1193⟩,⟨Z1956,Z5192,Z1956,Z1956⟩,⟨(R u113 Z2613 113),Z5993,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3672,(R (R Z7681 u64 64) u128 128),Z300⟩,⟨Z1403,(R (R Z4754 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2156,Z5418,Z2156,Z2156⟩,⟨Z2777,Z6412,Z2777,Z2777⟩⟩,⟨⟨Z714,Z3852,Z714,Z714⟩,⟨(R u93 Z1533 93),(R (R Z4834 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2293 u76 76),Z5570,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z2891 u128 128),(R (R Z6688 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u28 Z1003 28),(R (R Z4048 u8 8) u72 72),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1812 u103 103),(R (R Z4898 u8 8) u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u80 Z2474 80),(R Z5725 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3041,Z6875,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,(R (R Z7396 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1216,(R Z4521 u103 103),Z1216,Z1216⟩,⟨Z1983,(R Z5347 u84 84),Z1983,Z1983⟩,⟨Z2652,Z6064,Z2652,Z2652⟩⟩,⟨⟨(R Z455 u77 77),Z3708,(R (R Z7762 u64 64) u128 128),(R Z455 u77 77)⟩,⟨(R u28 Z1422 28),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨Z2182,Z5453,Z2182,Z2182⟩,⟨Z2804,Z6480,Z2804,Z2804⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3883,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2322 109),Z5606,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2959,Z6769,Z2959,Z2959⟩⟩,⟨⟨Z1107,Z4168,Z1107,Z1107⟩,⟨(R Z1840 u44 44),(R Z5087 u84 84),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2510 113),Z5757,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3080,Z6954,Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3182 u64 64),(R Z7130 u44 44),(R u65 Z28 65)⟩,⟨Z1138,(R Z4288 u84 84),Z1138,Z1138⟩,⟨Z1863,Z5124,Z1863,Z1863⟩,⟨(R u49 Z2531 49),Z5812,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,Z7572,(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),Z4620,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2044,(R Z5379 u84 84),Z2044,Z2044⟩,⟨(R u113 Z2719 113),Z6180,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3764,(R (R Z7814 u64 64) u128 128),(R Z511 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z4806 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2222,Z5508,Z2222,Z2222⟩,⟨Z2841,Z6580,Z2841,Z2841⟩⟩,⟨⟨Z941,(R (R Z4003 u8 8) u72 72),Z941,Z941⟩,⟨Z1723,(R (R Z4870 u8 8) u72 72),Z1723,Z1723⟩,⟨(R u109 Z2361 109),Z5653,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2992,(R Z6822 u44 44),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3261 u128 128),(R Z7273 u44 44),(R u65 Z62 65)⟩,⟨Z1172,(R Z4340 u103 103),Z1172,Z1172⟩,⟨Z1930,Z5159,Z1930,Z1930⟩,⟨(R u49 Z2578 49),(R Z5926 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z282,Z3635,Z7654,Z282⟩,⟨(R Z1355 u92 92),Z4703,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2084 45),(R (R Z5396 u84 84) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2762,Z6276,Z2762,Z2762⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3818,(R (R Z7847 u64 64) u128 128),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1505 29),(R (R Z4822 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2270,Z5550,Z2270,Z2270⟩,⟨Z2870,(R Z6644 u44 44),Z2870,Z2870⟩⟩,⟨⟨(R u28 Z991 28),(R (R Z4028 u8 8) u72 72),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1762,(R (R Z4886 u8 8) u72 72),Z1762,Z1762⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5710,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3023,Z6857,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3352,(R (R Z7369 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1198,Z4444,Z1198,Z1198⟩,⟨Z1962,(R Z5317 u84 84),Z1962,Z1962⟩,⟨(R u113 Z2617 113),(R Z6004 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z3680,Z7735,(R (R Z322 u8 8) u15 15)⟩,⟨(R Z1409 u92 92),(R (R Z4758 u8 8) u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2164,Z5424,Z2164,Z2164⟩,⟨Z2781,Z6428,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z3866,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1552,(R (R Z4838 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u45 Z2299 45),Z5588,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u49 Z2907 49),Z6704,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u28 Z1007 28),Z4132,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R Z1817 u103 103),(R (R Z4902 u8 8) u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2490 49),(R Z5731 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3045,(R (R Z6883 u64 64) u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z141,Z3458,Z7495,Z141⟩,⟨Z1229,Z4547,Z1229,Z1229⟩,⟨Z1990,(R Z5356 u84 84),Z1990,Z1990⟩,⟨Z2660,Z6080,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z471 12),Z3718,(R (R Z7775 u64 64) u128 128),(R u12 Z471 12)⟩,⟨(R u28 Z1426 28),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨Z2186,Z5457,Z2186,Z2186⟩,⟨Z2809,Z6533,Z2809,Z2809⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3958,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2329,Z5614,Z2329,Z2329⟩,⟨Z2970,(R (R Z6778 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z1117,Z4179,Z1117,Z1117⟩,⟨Z1847,Z5093,Z1847,Z1847⟩,⟨(R u113 Z2514 113),Z5783,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3099 u128 128),Z6962,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37765 ok37765)
