import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s36793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 1130538760896692312) (lf 57349)) (node (lf 1035927981531652258) (lf 13087719478) (lf 8707745998485074772004) (lf 1035927981531652258)) (node (lf 97926090784102505085681668) (lf 95667980976156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510288977) (lf 1144046255204073544) (lf 6510288977) (lf 6510288977))) (node (node (lf 1122313) (lf 3440927) (lf 7305658325498614562824) (lf 1122313)) (node (lf 97318524510351) (lf 107212987498526) (lf 1098987172541661254) (lf 97318524510351)) (node (lf 114912724082829) (lf 12214403126) (lf 114912724082829) (lf 114912724082829)) (node (lf 6912794663) (lf 1130537656016338952) (lf 6912794663) (lf 6912794663))) (node (node (lf 95668115988614) (lf 3490127) (lf 792716007184711692) (lf 95668115988614)) (node (lf 9002857885867424645268) (lf 107215269199936) (lf 8707836094666878156880) (lf 9002857885867424645268)) (node (lf 1744981) (lf 8264961085922410414108) (lf 1744981) (lf 1744981)) (node (lf 110620845065368920025317422) (lf 1071941933398343700) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269907) (lf 3219847) (lf 8781713106670514438158) (lf 1269907)) (node (lf 1400987) (lf 139646433460259) (lf 1400987) (lf 1400987)) (node (lf 123709622509781) (lf 95662746697774) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443547829) (lf 129754184507500) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597575) (lf 3195139) (lf 1130538762373087342) (lf 1597575)) (node (lf 3154485291) (lf 14362632278) (lf 9076843009546522525732) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 100066161770526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942147) (lf 131949717749838) (lf 942147) (lf 942147))) (node (node (lf 9597722763) (lf 3408175) (lf 1098975075229401096) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 783720904101576748) (lf 7969876246530466807864) (lf 8781505959233624260750)) (node (lf 61028331806795) (lf 12885917760) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175145191) (lf 1130517865075179532) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161191059) (lf 3277145) (lf 8560117989505461846028) (lf 14161191059)) (node (lf 101717107957927) (lf 1144019869408149568) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 8264925058224903012382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1974385) (lf 747687708499165220) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399822) (lf 3244417) (lf 6125057705276382412822) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 15033171984) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 8855392017465150701620) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 1130531062167699512) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 792714907404632072) (lf 4630814725)) (node (lf 11068532865973856010252) (lf 17047249022) (lf 9002839861568947552294) (lf 11068532865973856010252)) (node (lf 57730333745223) (lf 112161729380396) (lf 57730333745223) (lf 57730333745223)) (node (lf 8929278100447367282850) (lf 1130481580922486792) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017446539126980612) (lf 3473723) (lf 8781532959386884407304) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 864786796906020910) (lf 9076861034940148318264) (lf 12282405043)) (node (lf 53331750412361) (lf 139651667968076) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727060930637) (lf 96767426281486) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339626117) (lf 3309923) (lf 9076473702282449567758) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 112161125793868) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 86869740732446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507191877809) (lf 96768164585510) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 352291) (lf 10939334672) (lf 8560181045397803286550) (lf 352291)) (node (lf 8523341855) (lf 95662343831568) (lf 8523341855) (lf 8523341855)) (node (lf 6510321693) (lf 1008906380411404342) (lf 6510321693) (lf 6510321693)) (node (lf 16443580633) (lf 1062957274601717828) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1543626759) (lf 3391763) (lf 8781325793804024987656) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 1008892084880957468) (lf 972878686393663544) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 123156980039726) (lf 15772262603) (lf 15772262603)) (node (lf 15906676933) (lf 891797947497889800) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204107) (lf 3342661) (lf 8560262102494514708488) (lf 17043571204107)) (node (lf 93091568025198314593337364) (lf 98966986260532) (lf 7969930297422576746566) (lf 93091568025198314593337364)) (node (lf 101553901350691461298487312) (lf 131956428636256) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507057627309) (lf 1098963530759962638) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256777044239291965446) (lf 3473779) (lf 1098975075632054286) (lf 10256777044239291965446)) (node (lf 516139) (lf 1008923970718318659) (lf 516139) (lf 516139)) (node (lf 9076798002144061571270) (lf 1144008871808401452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880275) (lf 1130534359494672422) (lf 16577880275) (lf 16577880275))) (node (node (lf 810742502000967812) (lf 139648916504592) (lf 891809494249029668) (lf 810742502000967812)) (node (lf 106115557171377) (lf 112155421147152) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523620447) (lf 1144026463994478664) (lf 8523620447) (lf 8523620447)) (node (lf 2056435) (lf 1130538759688732742) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 155655) (lf 8523751521) (lf 1130534363923857512) (lf 155655)) (node (lf 3825524773) (lf 589891) (lf 8707755005684329529380) (lf 3825524773)) (node (lf 125908377247941) (lf 10469572636) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305049) (lf 112158508171340) (lf 15101305049) (lf 15101305049))) (node (node (lf 4899086345) (lf 3162407) (lf 8707610875103090622472) (lf 4899086345)) (node (lf 131403519221927) (lf 107212987547678) (lf 1062963873080770640) (lf 131403519221927)) (node (lf 114912724033677) (lf 117659958689846) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257831) (lf 1130481581190922252) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898505) (lf 3244369) (lf 792724803277864972) (lf 44531361898505)) (node (lf 31339772698647) (lf 105558351306816) (lf 9003056057440805912656) (lf 31339772698647)) (node (lf 64327403610133) (lf 7822338307344378200092) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192090799) (lf 1130494776001740822) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10478164998020038606868) (lf 3441021) (lf 7674584206371291693076) (lf 10478164998020038606868)) (node (lf 1548349) (lf 10469212176) (lf 1548349) (lf 1548349)) (node (lf 123159866687700) (lf 95665833754670) (lf 123159866687700) (lf 123159866687700)) (node (lf 2023543) (lf 134152231018612) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3293443) (lf 7969624018563054534664) (lf 1335443)) (node (lf 11611234443) (lf 15033172035) (lf 882802295128490022) (lf 11611234443)) (node (lf 126458200121538) (lf 10603839518) (lf 126458200121538) (lf 126458200121538)) (node (lf 1990885) (lf 9371909876321398472788) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 3522863) (lf 7674674271766769500168) (lf 13624500363)) (node (lf 132504104607917) (lf 918828892922937388) (lf 7969885253729721565240) (lf 132504104607917)) (node (lf 61028197523471) (lf 14227767368) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976939) (lf 1130531059214909452) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3473755) (lf 8707754992490189996044) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 8322089027) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 7084360459103108497438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211049) (lf 828752501791981604) (lf 7584211049) (lf 7584211049))) (node (node (lf 8191210140077751713934) (lf 85766403489808) (lf 7674584207470803320854) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 85766739034128) (lf 12684992669) (lf 12684992669)) (node (lf 2056415) (lf 8855446060660679245876) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 1130534360702631992) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 8707529810309797806088) (lf 13221568645)) (node (lf 130303739125901) (lf 783715955829489692) (lf 8560181054193896308774) (lf 130303739125901)) (node (lf 57729796874309) (lf 123156845821996) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 1130485978969063432) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835723) (lf 3375425) (lf 7969885227341442498568) (lf 112711552835723)) (node (lf 16308953267) (lf 95668451000366) (lf 8707755023276515573828) (lf 16308953267)) (node (lf 53331750412305) (lf 16107044942) (lf 53331750412305) (lf 53331750412305)) (node (lf 59930162339885) (lf 1130511268139532302) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 810733704834072708) (lf 3228009) (lf 7674584203072756809742) (lf 810733704834072708)) (node (lf 1515577) (lf 1144026468625399884) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1008893186271871006) (lf 119311441748167) (lf 119311441748167)) (node (lf 132506789224625) (lf 828753601303609382) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1400995) (lf 112163272884240) (lf 8707908120375079010326) (lf 1400995)) (node (lf 17114341567) (lf 98961281417232) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 918839882334961728) (lf 8389369933) (lf 8389369933)) (node (lf 135256306680024) (lf 1130537660042870852) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 4765048839) (lf 3162391) (lf 7231862342004387381256) (lf 4765048839)) (node (lf 1433647) (lf 107212853706780) (lf 1098979475960266808) (lf 1433647)) (node (lf 59928551710789) (lf 100067638165556) (lf 59928551710789) (lf 59928551710789)) (node (lf 15369543845) (lf 936823497538797576) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 3260743) (lf 8707908112678497615880) (lf 43432789811215)) (node (lf 134702322573461) (lf 918834390481076278) (lf 9002947965552190685254) (lf 134702322573461)) (node (lf 16107839692) (lf 139654083887216) (lf 16107839692) (lf 16107839692)) (node (lf 8855504637150434525356) (lf 1130494775867523092) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 819742003734659206) (lf 3277173) (lf 9076626824669780443150) (lf 819742003734659206)) (node (lf 1564861) (lf 1080987066810892384) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061472918) (lf 1008900880974069804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 101166882185272) (lf 2007157) (lf 2007157))) (node (node (lf 8412526040113556504708) (lf 10940022812) (lf 1062946280089419812) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 1144026463994478608) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6376054815) (lf 139646433083464) (lf 6376054815) (lf 6376054815)) (node (lf 8389566525) (lf 1062963871671484496) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 1106053) (lf 8389533761) (lf 1130534364192292972) (lf 1106053)) (node (lf 7046897703) (lf 13691805772) (lf 8781587017975575740452) (lf 7046897703)) (node (lf 954875284410613892) (lf 117658213859356) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 843877) (lf 1008918475039309900) (lf 843877) (lf 843877))) (node (node (lf 9195012228) (lf 3326247) (lf 828759097586679816) (lf 9195012228)) (node (lf 131403384971431) (lf 1008913529518686238) (lf 1098997068146311256) (lf 131403384971431)) (node (lf 121509793800333) (lf 139650191573046) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781959) (lf 96767426265100) (lf 16577781959) (lf 16577781959))) (node (node (lf 1225023080250851340) (lf 3539285) (lf 882802293383659532) (lf 1225023080250851340)) (node (lf 65424633258007) (lf 1008911876090257472) (lf 8707908156658962727000) (lf 65424633258007)) (node (lf 119311307530389) (lf 954848891231698972) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773485231) (lf 1130511268676403222) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12684861589) (lf 3359103) (lf 8560036929110215540756) (lf 12684861589)) (node (lf 8389140541) (lf 12080021520) (lf 8389140541) (lf 8389140541)) (node (lf 778267) (lf 1008901982364893230) (lf 778267) (lf 778267)) (node (lf 13798732086116386390102) (lf 882806692436803640) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 872488965) (lf 3449251) (lf 6124958618387998687240) (lf 872488965)) (node (lf 8633859947400709554314) (lf 16107724912) (lf 1044931881714122790) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 131951999451166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 1080987064193646688) (lf 1990887) (lf 1990887))) (node (node (lf 24740152582155) (lf 3506485) (lf 8781478916191355863048) (lf 24740152582155)) (node (lf 131954281685166) (lf 1008900880973979692) (lf 7969930289725995352120) (lf 131954281685166)) (node (lf 100949364644900102929465358) (lf 1015880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1130537656284774412) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 3375457) (lf 8781695091172493295628) (lf 46732801187861)) (node (lf 100617327796375) (lf 112155421147171) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587159) (lf 819742001921966110) (lf 48934106587159) (lf 48934106587159)) (node (lf 7584194641) (lf 936838892849070116) (lf 7584194641) (lf 7584194641))) (node (node (lf 15101075613) (lf 95668450738192) (lf 828759098526203926) (lf 15101075613)) (node (lf 4362592303) (lf 1144000075715018768) (lf 4362592303) (lf 4362592303)) (node (lf 1728667) (lf 8265006136212335362102) (lf 1728667) (lf 1728667)) (node (lf 140204310192311) (lf 891820486613844036) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 6124994647185017716744) (lf 11074183301)) (node (lf 103915728511117) (lf 878307490923020316) (lf 8560262118987189125158) (lf 103915728511117)) (node (lf 57729259970569) (lf 98967723868206) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 96767426232328) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 3506497) (lf 9002902895471056437256) (lf 112711552966797)) (node (lf 64324987412517) (lf 1080959575597277230) (lf 9002947964452679057476) (lf 64324987412517)) (node (lf 62128917192781) (lf 123159530176596) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016382146554406048989228) (lf 1130517865209397262) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 954862087519248516) (lf 3260781) (lf 7674593210272011567118) (lf 954862087519248516)) (node (lf 4362543157) (lf 131952334995534) (lf 4362543157) (lf 4362543157)) (node (lf 119311441649815) (lf 1144001175227432990) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919390896) (lf 1130512369261789222) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3020201989) (lf 117653516083216) (lf 7305658340891777351716) (lf 3020201989)) (node (lf 12819226783) (lf 105558351282192) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 8855446067257749012544) (lf 15101305037) (lf 15101305037)) (node (lf 135255501242552) (lf 972886381565771846) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 8560027915313891016712) (lf 13355786375)) (node (lf 61027123585063) (lf 774708756708950046) (lf 972885283463430212) (lf 61027123585063)) (node (lf 59929625468997) (lf 12080234548) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986815079) (lf 1044920334828765192) (lf 7986815079) (lf 7986815079))) (node (node (lf 81605370723237347941498886) (lf 3391821) (lf 8781713103371979554824) (lf 81605370723237347941498886)) (node (lf 134702591025317) (lf 963877534855512118) (lf 8707908146763358076998) (lf 134702591025317)) (node (lf 1728595) (lf 6715326497336932417564) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1130504671472320532) (lf 1957999) (lf 1957999))) (node (node (lf 963870386419851398) (lf 3211639) (lf 8560181040999756775438) (lf 963870386419851398)) (node (lf 2056381) (lf 123158389555296) (lf 2056381) (lf 2056381)) (node (lf 48934106603593) (lf 1008900882853265452) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724936101522781798484) (lf 108863463579718) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6912598055) (lf 13087522846) (lf 7231952429390097743908) (lf 6912598055)) (node (lf 680003) (lf 139646433083408) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 1144030862041055304) (lf 15101321431) (lf 15101321431)) (node (lf 8523800687) (lf 1130538760359821392) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1597573) (lf 1729451534465237056) (lf 1130538762238869612) (lf 1597573)) (node (lf 7046733833) (lf 1597518) (lf 8707836070477622345764) (lf 7046733833)) (node (lf 1630279) (lf 139648446742556) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 1080981565829988430) (lf 942183) (lf 942183))) (node (node (lf 1138699) (lf 3391789) (lf 972874285662797832) (lf 1138699)) (node (lf 8781505959783715651750) (lf 89620801880094) (lf 1071986465498316908) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 116561118134336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 882790748511567884) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3473751) (lf 1044931879969292300) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1080971125838446656) (lf 9076861061328427384936) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 8264916051025648255006) (lf 119311307415701) (lf 119311307415701)) (node (lf 1080995317913796782) (lf 1062934734277804054) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1302559) (lf 3506559) (lf 8707754996888236507156) (lf 1302559)) (node (lf 4094009373) (lf 13690830864) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608356753915930) (lf 819754096549871668) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798732086115580952630) (lf 1130517868027969592) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 7674485120582419595272) (lf 1409392645)) (node (lf 11068532865973856059428) (lf 1597564) (lf 7674674288259443916838) (lf 11068532865973856059428)) (node (lf 40136939708425) (lf 98967589650476) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 138002668584987) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 3473719) (lf 7674728314962298044424) (lf 42333143965709)) (node (lf 3557187603) (lf 94568939749420) (lf 8707836081472738623544) (lf 3557187603)) (node (lf 44535523156041) (lf 117661435084876) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930667) (lf 1130493675953225742) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182981059645553156100) (lf 3514795) (lf 792716007318929422) (lf 10182981059645553156100)) (node (lf 135802505322663) (lf 1008918479804039244) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 8265060166213724373022) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107217) (lf 1130533259848810532) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15033958558) (lf 100060054863888) (lf 1107982275423682582) (lf 15033958558)) (node (lf 4228309023) (lf 94563234840592) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 1008906378532208694) (lf 1810525) (lf 1810525)) (node (lf 16577896633) (lf 972885282054144068) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1006706695) (lf 3457297) (lf 7674521149379438624776) (lf 1006706695)) (node (lf 130304812884133) (lf 918841536836894748) (lf 9076843010646034153510) (lf 130304812884133)) (node (lf 57730333745161) (lf 112161863598126) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 882780298318929928) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828892453707914) (lf 3195205) (lf 8707800026287440527368) (lf 918828892453707914)) (node (lf 33538661720085) (lf 864790095440904244) (lf 8707908145663846449220) (lf 33538661720085)) (node (lf 53331750363153) (lf 123159664394326) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057873069) (lf 1062934733740933134) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832447049751) (lf 3309935) (lf 936845489046421518) (lf 47832447049751)) (node (lf 12953526453) (lf 8322138179) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164759) (lf 819749698503360556) (lf 135804116164759) (lf 135804116164759)) (node (lf 111830139851395719213236274) (lf 1130531060959739942) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 99517413499013) (lf 131954482479120) (lf 8707610890496253411364) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 123151745351696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832738461) (lf 954875276826345544) (lf 14832738461) (lf 14832738461)) (node (lf 1040507) (lf 1062958374113345606) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 9076536749378697986056) (lf 11208417415)) (node (lf 11142328842320922066958) (lf 819741998096760862) (lf 972886382975057990) (lf 11142328842320922066958)) (node (lf 100344827939109294114947084) (lf 131953475846196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927751) (lf 1071941932593037320) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206178758790) (lf 3359055) (lf 792711609138135052) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 100066497888310) (lf 8781713137456840015942) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 8264916049926136627228) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324303) (lf 1044920335634071572) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 221203) (lf 3309943) (lf 8707836058382994440206) (lf 221203)) (node (lf 2056383) (lf 131949717749827) (lf 2056383) (lf 2056383)) (node (lf 1549291054346977364) (lf 819750794927980590) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 13724936101521842143284) (lf 118759068229720) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 100617059360903) (lf 13087653934) (lf 8707691955289546227748) (lf 100617059360903)) (node (lf 1728707) (lf 1080987063388209168) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 1080987063388209224) (lf 14967038111) (lf 14967038111)) (node (lf 1148555360443678942) (lf 1130533263338471512) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 90117) (lf 8523849841) (lf 1062977065811017832) (lf 90117)) (node (lf 1035923583015338118) (lf 12886237248) (lf 9002893903664964468772) (lf 1035923583015338118)) (node (lf 97926681079912863791333380) (lf 98966515908636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 139646433460296) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1140924423) (lf 3473695) (lf 7674593206973476683784) (lf 1140924423)) (node (lf 131403519221931) (lf 918823944785068062) (lf 1107994371796418630) (lf 131403519221931)) (node (lf 130305886871749) (lf 112162400469046) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927463) (lf 1107970729612066824) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206178758790) (lf 3539279) (lf 792723703766220812) (lf 783713206178758790)) (node (lf 1499191) (lf 918839888039215168) (lf 8781623070961850581072) (lf 1499191)) (node (lf 48933972369477) (lf 8265006121918684200988) (lf 48933972369477) (lf 48933972369477)) (node (lf 110621361578709332567638062) (lf 1130534358286712852) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1269899) (lf 3375485) (lf 9076861011850404134926) (lf 1269899)) (node (lf 2056363) (lf 139648916504700) (lf 2056363) (lf 2056363)) (node (lf 14564384981) (lf 963865983540854830) (lf 14564384981) (lf 14564384981)) (node (lf 16443416757) (lf 138004548419692) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1204363) (lf 3219847) (lf 1130538762775740532) (lf 1204363)) (node (lf 3154468875) (lf 14362001475) (lf 9003074047650059616292) (lf 3154468875)) (node (lf 98531217821732469624815622) (lf 105563719991326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 1144046255204073550) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 3440943) (lf 1107982274484158472) (lf 11476770955)) (node (lf 106114751783085) (lf 878297596391964716) (lf 8707746009480191049784) (lf 106114751783085)) (node (lf 61028331806791) (lf 139650862661696) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175145189) (lf 972862741059141644) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013723795) (lf 3293529) (lf 8707691942095406694412) (lf 12013723795)) (node (lf 101717107957911) (lf 112163272884296) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 8855220868584682405918) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946281) (lf 1130494776941264932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86441664369572064459407374) (lf 1335312) (lf 792723704437309462) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 16107044880) (lf 12953559197) (lf 12953559197)) (node (lf 1810587) (lf 954862085371232308) (lf 1810587) (lf 1810587)) (node (lf 17114783959) (lf 1062950677531951160) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 7305577260705321746440) (lf 9463472261)) (node (lf 97318390292645) (lf 734173611149213724) (lf 7674728331454972461094) (lf 97318390292645)) (node (lf 48933166964745) (lf 11543363628) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 698139315229851656) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136196747268) (lf 3506491) (lf 9002893888271801679880) (lf 81000834017453136196747268)) (node (lf 12148170899) (lf 864786790463569966) (lf 7674737355146901635140) (lf 12148170899)) (node (lf 62127843434569) (lf 14227767374) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930605) (lf 138000521609230) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525670533) (lf 3342691) (lf 6125057700878335901710) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 112158508154947) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 1144001175227056158) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507057856721) (lf 96768164323366) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 417827) (lf 4832387088) (lf 8707754997987748134934) (lf 417827)) (node (lf 12953575607) (lf 95665833492496) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 9371954895824997842998) (lf 6241820749) (lf 6241820749)) (node (lf 16443580601) (lf 1130533261996294212) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4764852231) (lf 3424531) (lf 6125057697579801018376) (lf 4764852231)) (node (lf 8707709976289488486540) (lf 1080953531236483100) (lf 1044936280431722552) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 131953073193006) (lf 13758980235) (lf 13758980235)) (node (lf 15906676901) (lf 1130512367248523272) (lf 15906676901) (lf 15906676901))) (node (node (lf 25839664226315) (lf 3162439) (lf 8707836055084459556872) (lf 25839664226315)) (node (lf 101716973740197) (lf 1144013272338382900) (lf 8560226107782356140102) (lf 101716973740197)) (node (lf 101553901350691461164236816) (lf 15033401440) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 130307497500845) (lf 1130537656418992142) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488007) (lf 3178869) (lf 7674674275065304383502) (lf 100615985488007)) (node (lf 1007679) (lf 1080981565829988419) (lf 1007679) (lf 1007679)) (node (lf 8191327264458147414166) (lf 7822338316140471222316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880243) (lf 1130537658029604902) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026919682631049378) (lf 139646432993296) (lf 936845490522816548) (lf 1026919682631049378)) (node (lf 12953559225) (lf 954875276826345488) (lf 12953559225) (lf 12953559225)) (node (lf 6510338079) (lf 123151745400904) (lf 6510338079) (lf 6510338079)) (node (lf 2056427) (lf 1130522267685158992) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 286739) (lf 8523751489) (lf 1130537662458789992) (lf 286739)) (node (lf 2617548809) (lf 1597512) (lf 7969930278730879074340) (lf 2617548809)) (node (lf 117111747289221) (lf 112160655638556) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305041) (lf 1144026463994495052) (lf 15101305041) (lf 15101305041))) (node (node (lf 9740205138888510980100) (lf 3211559) (lf 8781397851398063046664) (lf 9740205138888510980100)) (node (lf 105015240155279) (lf 963857187447791646) (lf 1071971072335528016) (lf 105015240155279)) (node (lf 130306960662733) (lf 123157516910646) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577847527) (lf 1130484879725854732) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361882121) (lf 3342673) (lf 6789149493632830849036) (lf 44531361882121)) (node (lf 65424767508519) (lf 107215269249088) (lf 9076843033735778336848) (lf 65424767508519)) (node (lf 64327135043605) (lf 918820094212669468) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735783) (lf 96767426347030) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10478164998020038606860) (lf 3473789) (lf 8560027921910960783380) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 10603446288) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 1144009971320078382) (lf 761931) (lf 761931)) (node (lf 69826975260759) (lf 138005085290612) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1597587) (lf 3318163) (lf 8559919828922833928200) (lf 1597587)) (node (lf 15772000427) (lf 15033983072) (lf 891809494383247398) (lf 15772000427)) (node (lf 117661100425350) (lf 116558836432926) (lf 117661100425350) (lf 117661100425350)) (node (lf 1876163) (lf 9372026969911710318676) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3391797) (lf 7969822176946659196936) (lf 7453250302387237781643)) (node (lf 105564995961004) (lf 918841537910636588) (lf 8707755016679445807160) (lf 105564995961004)) (node (lf 100949364644900102929465414) (lf 14362001480) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960523) (lf 1062934733606715404) (lf 7449960523) (lf 7449960523))) (node (node (lf 1220629) (lf 3490139) (lf 7969930265536739541004) (lf 1220629)) (node (lf 101717107859607) (lf 13087244360) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 8264952079822667284510) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856913489) (lf 1130504672546062372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12953313437) (lf 89620801110032) (lf 8560027923010472411158) (lf 12953313437)) (node (lf 864795044384964764) (lf 85767141687312) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1826971) (lf 1008905280899776564) (lf 1826971) (lf 1826971)) (node (lf 16577650871) (lf 1130537659237564472) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 8781316786604770230280) (lf 10000375941)) (node (lf 103915728511141) (lf 810737553593761820) (lf 8707755006783841157158) (lf 103915728511141)) (node (lf 44535120437257) (lf 131952938975276) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 738675560167014408) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049477) (lf 3408193) (lf 8560181037701221892104) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 107214061289518) (lf 7969930296323065118788) (lf 8929043885775664726162)) (node (lf 62127843434513) (lf 1015886) (lf 62127843434513) (lf 62127843434513)) (node (lf 68726792233005) (lf 891797947900542990) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954848892909928580) (lf 3309929) (lf 8560027918612425900046) (lf 954848892909928580)) (node (lf 35737953558581) (lf 117653516173379) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881991) (lf 9371954882630858309662) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587536) (lf 1130504672680280102) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1466531) (lf 10939383824) (lf 9076861016248450646038) (lf 1466531)) (node (lf 12819292335) (lf 1144013269854748688) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 8265060184905422045248) (lf 6241755165) (lf 6241755165)) (node (lf 135256306679992) (lf 1130538759554515012) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 9597689991) (lf 3277079) (lf 7305649318299359805448) (lf 9597689991)) (node (lf 25841409253391) (lf 1144003926019784732) (lf 1107986675215024184) (lf 25841409253391)) (node (lf 59928820162629) (lf 105565196386356) (lf 59928820162629) (lf 59928820162629)) (node (lf 9003074085041038983332) (lf 1130517864806744072) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43433863553039) (lf 3293511) (lf 8781695088973470040072) (lf 43433863553039)) (node (lf 103916265447589) (lf 100060793167926) (lf 9076734941847163109446) (lf 103916265447589)) (node (lf 131956429430988) (lf 17046683772) (lf 131956429430988) (lf 131956429430988)) (node (lf 1080994218401956012) (lf 96767426330644) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 963857191810515078) (lf 3309941) (lf 7674728318260832927758) (lf 963857191810515078)) (node (lf 1548467) (lf 1080987068958376032) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 8855392013067104190508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415253) (lf 138001058758712) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1368103) (lf 10469531676) (lf 1071953479344177188) (lf 1368103)) (node (lf 565315) (lf 116553870327824) (lf 565315) (lf 565315)) (node (lf 8523604047) (lf 963886874261880904) (lf 8523604047) (lf 8523604047)) (node (lf 68727329366077) (lf 1130533262801600592) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1138821) (lf 8389402689) (lf 1099008061853302892) (lf 1138821)) (node (lf 7046750217) (lf 639011) (lf 9002947946860493013028) (lf 7046750217)) (node (lf 1026932878448541828) (lf 123155772080156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 876645) (lf 1144026463994871884) (lf 876645) (lf 876645))) (node (node (lf 9195012228) (lf 3457321) (lf 882802293115224072) (lf 9195012228)) (node (lf 131404458746023) (lf 1080953531370700830) (lf 1062977067220303976) (lf 131404458746023)) (node (lf 130305886822541) (lf 12885491776) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 138000521592844) (lf 16577781927) (lf 16577781927))) (node (node (lf 1225023080250851336) (lf 3359063) (lf 891809492638416908) (lf 1225023080250851336)) (node (lf 65424633159703) (lf 1008913531800387648) (lf 9003074076237361938520) (lf 65424633159703)) (node (lf 117112149942421) (lf 8855446047466539712540) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773452463) (lf 1130517865746268182) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14832345237) (lf 3383707) (lf 891809493175287828) (lf 14832345237)) (node (lf 4094074925) (lf 12214255632) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 9371954891426951331886) (lf 680011) (lf 680011)) (node (lf 13798732086116386390070) (lf 1130511270958104632) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 792711608869699592) (lf 1409359877)) (node (lf 1417261) (lf 1015843) (lf 1062946280223637542) (lf 1417261)) (node (lf 44535120453701) (lf 10604216350) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 9372026976508780085344) (lf 1892547) (lf 1892547))) (node (node (lf 15944059559941) (lf 3359031) (lf 9002839845076273135624) (lf 15944059559941)) (node (lf 131954281685164) (lf 1008913530458210348) (lf 8560226100085774745656) (lf 131954281685164)) (node (lf 100949364644900102929432590) (lf 17046683720) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 1130538755796418572) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981046450943836164) (lf 3408225) (lf 8781713105571002810380) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 112161125417036) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 8855301933377975222302) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161873) (lf 1130517866685792292) (lf 7584161873) (lf 7584161873))) (node (node (lf 12886196380) (lf 95662008287248) (lf 936845489583292438) (lf 12886196380)) (node (lf 4362592287) (lf 86869740339216) (lf 4362592287) (lf 4362592287)) (node (lf 2056395) (lf 963870381587365942) (lf 2056395) (lf 2056395)) (node (lf 9372058511608756486326) (lf 1130512371275055172) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221666949) (lf 3326223) (lf 792716006916276232) (lf 13221666949)) (node (lf 130304812916909) (lf 85766739353628) (lf 8707836071577133973542) (lf 130304812916909)) (node (lf 57730333810761) (lf 100067235512366) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 138000521560072) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907278172292) (lf 3522881) (lf 9076689871766028861448) (lf 774704907278172292)) (node (lf 31339638464533) (lf 95668451377198) (lf 9076734940747651481668) (lf 31339638464533)) (node (lf 53331750395921) (lf 131955623329876) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016824881924623630434348) (lf 1130522263255973902) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1237015) (lf 3162479) (lf 8560036925811680657422) (lf 1237015)) (node (lf 106115288719541) (lf 131948912164931) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415255) (lf 8264925065921484406828) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367650955440) (lf 1130517866820010022) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6778363941) (lf 123156241842192) (lf 7674593222366639472676) (lf 6778363941)) (node (lf 17114325167) (lf 105561438289936) (lf 17114325167) (lf 17114325167)) (node (lf 15101304989) (lf 1008911877969543232) (lf 15101304989) (lf 15101304989)) (node (lf 134155989614776) (lf 1130522267014070342) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 10134610055) (lf 3391773) (lf 8707601867903835865096) (lf 10134610055)) (node (lf 61026049777679) (lf 783715955963707422) (lf 1044942877501489220) (lf 61026049777679)) (node (lf 59928551661581) (lf 116560312827956) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274567) (lf 1130531058946473992) (lf 7047274567) (lf 7047274567))) (node (node (lf 81605370723245044590043142) (lf 3457357) (lf 9003074032256896827400) (lf 81605370723245044590043142)) (node (lf 134702591025301) (lf 1008906383028650038) (lf 8781695123058330501190) (lf 134702591025301)) (node (lf 5839167571) (lf 711654508266242076) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574799) (lf 1130512368053829652) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7896026205551422750854) (lf 3228023) (lf 7969930266636251168782) (lf 7896026205551422750854)) (node (lf 1564851) (lf 1144037461594194016) (lf 1564851) (lf 1564851)) (node (lf 53332287348809) (lf 9371954890327439704108) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724936101522781798452) (lf 138001998282822) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 30239724199943) (lf 11544059948) (lf 7674674287159932289060) (lf 30239724199943)) (node (lf 1614019) (lf 1080980466318344208) (lf 1614019) (lf 1614019)) (node (lf 17114603743) (lf 1008923970718318664) (lf 17114603743) (lf 17114603743)) (node (lf 69826975227999) (lf 1044953871208480856) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 1138823) (lf 1729451533659799616) (lf 1099009161364930670) (lf 1138823)) (node (lf 7046897673) (lf 14228414548) (lf 9002983975657512042532) (lf 7046897673)) (node (lf 47834058006599) (lf 94568603549726) (lf 47834058006599) (lf 47834058006599)) (node (lf 843811) (lf 1080987063388209230) (lf 843811) (lf 843811))) (node (node (lf 1006739467) (lf 3457325) (lf 1044931879700856840) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 86869740642334) (lf 1108015262517346412) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 117660629778496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047258185) (lf 1130511268005314572) (lf 7047258185) (lf 7047258185))) (node (node (lf 82814444134824463330082835) (lf 3539287) (lf 1062946278478807052) (lf 82814444134824463330082835)) (node (lf 93696104703966975552176150) (lf 105564056027200) (lf 9076870070726705397868) (lf 93696104703966975552176150)) (node (lf 134704738771093) (lf 774706005648179230) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144046262788374702) (lf 1130533258909286422) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10551816850382935736334) (lf 3539327) (lf 8707836061681529323540) (lf 10551816850382935736334)) (node (lf 8389107757) (lf 638992) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 8265006135112823734324) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 972878684984377400) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 8559928836122088685576) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 17046683683) (lf 7969822193439333613606) (lf 11068532857727317475340)) (node (lf 48933703852103) (lf 100067101294636) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925283) (lf 698134917183275016) (lf 1925283) (lf 1925283))) (node (node (lf 42334217707533) (lf 3359035) (lf 7969876220142187741192) (lf 42334217707533)) (node (lf 7717953587) (lf 107213927448620) (lf 9002983986652628320312) (lf 7717953587)) (node (lf 53331750412365) (lf 123158993305676) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792478797) (lf 747675606019432462) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339626131) (lf 3162467) (lf 6789077437138304417806) (lf 99516339626131)) (node (lf 135801968320663) (lf 1080976071694614604) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003799) (lf 963857187447881758) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507192107185) (lf 1071946881670430756) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15033958556) (lf 105564055535632) (lf 7674728322658879438870) (lf 15033958556)) (node (lf 8523341879) (lf 1080958476085461008) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 8855401025763917086774) (lf 6510321749) (lf 6510321749)) (node (lf 16577798361) (lf 1130522266879852612) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1543577607) (lf 3490065) (lf 7969669054559328321544) (lf 1543577607)) (node (lf 130303739076749) (lf 89620667285532) (lf 9076861025044543668262) (lf 130303739076749)) (node (lf 1663051) (lf 11677581358) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 882790748243132424) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 3227973) (lf 8781587002582412951560) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 1008905279020367907) (lf 8781695121958818873412) (lf 64324987297813)) (node (lf 62127843385361) (lf 131955757547606) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307900154029) (lf 1130533258372415502) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10256632915856606773254) (lf 3375473) (lf 972874286065451022) (lf 10256632915856606773254)) (node (lf 105565532897460) (lf 139646433083459) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804653068487) (lf 8265006130714777223212) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 1062940781927301158) (lf 16577896691) (lf 16577896691))) (node (node (lf 125906229502117) (lf 10939760656) (lf 9002758795676143108132) (lf 125906229502117)) (node (lf 106115691389105) (lf 131948912115728) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 1008918473160097864) (lf 1826911) (lf 1826911)) (node (lf 1007731) (lf 1130533262130511942) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 792724803009429512) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 864780749256523806) (lf 1044943977013116998) (lf 11142328850567594852366)) (node (lf 100344827939107644646129676) (lf 12080611380) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927719) (lf 1071931486360158216) (lf 7449927719) (lf 7449927719))) (node (node (lf 86871016292486) (lf 3408207) (lf 6789041407241773760524) (lf 86871016292486)) (node (lf 9002857885867424759956) (lf 100063880175670) (lf 9003074066341757288518) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 774704906136551452) (lf 16309215443) (lf 16309215443)) (node (lf 61030076637231) (lf 1130531059751780372) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 221195) (lf 3342711) (lf 8781623034677966864398) (lf 221195)) (node (lf 1466539) (lf 131954482577520) (lf 1466539) (lf 1466539)) (node (lf 1549287205854937160) (lf 7896026214343152943150) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16443662549) (lf 138003206242392) (lf 16443662549) (lf 16443662549))) (node (node (lf 127005875364007) (lf 12080930868) (lf 9002839860469435924516) (lf 127005875364007)) (node (lf 1613893) (lf 139646433460240) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 123153624596552) (lf 17114587295) (lf 17114587295)) (node (lf 1148555360443678910) (lf 1071975468972752984) (lf 1148555360443678910) (lf 1148555360443678910)))))) (node (node (node (node (node (lf 155653) (lf 8523849825) (lf 1130533264412213352) (lf 155653)) (node (lf 1035927981061849222) (lf 12885450816) (lf 7674737337554715590692) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 100066027552796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321433) (lf 1008918473160114252) (lf 15101321433) (lf 15101321433))) (node (node (lf 1140924421) (lf 3490079) (lf 7969741112153366380552) (lf 1140924421)) (node (lf 105015240155303) (lf 89620801503262) (lf 972891880533196880) (lf 105015240155303)) (node (lf 112713566560397) (lf 12214452278) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577798375) (lf 1130538755527983112) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 3178833) (lf 7674584201973245181964) (lf 9346855575561)) (node (lf 31339772796967) (lf 918841539252813888) (lf 8707908152260916215888) (lf 31339772796967)) (node (lf 64327403610181) (lf 954848888547246108) (lf 64327403610181) (lf 64327403610181)) (node (lf 110621361578709332299202606) (lf 1130537656821645332) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1286173) (lf 3391869) (lf 6789077440436839301140) (lf 1286173)) (node (lf 2056347) (lf 139646433460291) (lf 2056347) (lf 2056347)) (node (lf 15101272279) (lf 1008901980485697582) (lf 15101272279) (lf 15101272279)) (node (lf 134705544077493) (lf 130853696135278) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1335435) (lf 3227907) (lf 792710509358055432) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 15033172003) (lf 9076861023945032040484) (lf 90068884478223274941366282)) (node (lf 98531217821735768159698950) (lf 10603790366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 8855401042256591503444) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3457327) (lf 7231952413996934955016) (lf 13624254603)) (node (lf 132503030849709) (lf 810742501865848876) (lf 9002893914660080746552) (lf 132503030849709)) (node (lf 44535523106831) (lf 13690830920) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957033582820) (lf 1130522263121756172) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161207443) (lf 3359067) (lf 7674737324360576057356) (lf 14161207443)) (node (lf 135802102669491) (lf 5235081283) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 783713204902936606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211053) (lf 96768030367780) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671546511) (lf 548880) (lf 6789140491931134230550) (lf 10671546511)) (node (lf 12685058221) (lf 1015824) (lf 12685058221) (lf 12685058221)) (node (lf 1827027) (lf 9371900851529957670964) (lf 1827027) (lf 1827027)) (node (lf 17114783927) (lf 1130533261190987832) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10000343173) (lf 3358987) (lf 7674512142180183867400) (lf 10000343173)) (node (lf 97318390292621) (lf 711654507528044572) (lf 8707745999584586399782) (lf 97318390292621)) (node (lf 57729259986953) (lf 116559775957036) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 1130484879457419272) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 3522875) (lf 9076680864566774104072) (lf 95118293049483)) (node (lf 16308936883) (lf 95662344003630) (lf 7969885260326791331908) (lf 16308936883)) (node (lf 44535523123217) (lf 14362001486) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722466349) (lf 828747553117241358) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136348821) (lf 3178857) (lf 792723703900438542) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 112163273277516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 954849990743326750) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856689) (lf 138000521805862) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1351843) (lf 13086818320) (lf 8560226081394077073430) (lf 1351843)) (node (lf 12953575599) (lf 1144009971319816208) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 1144014369366966326) (lf 8389369941) (lf 8389369941)) (node (lf 16443449529) (lf 1071964473856475204) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 2617434119) (lf 3195157) (lf 792723703497785352) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 89620667662364) (lf 1062950678941237304) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 11677958190) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443547845) (lf 936823494652682248) (lf 16443547845) (lf 16443547845))) (node (node (lf 25839664226311) (lf 3211591) (lf 8781623031379431981064) (lf 25839664226311)) (node (lf 101716973740181) (lf 864791194952532022) (lf 8707800060372300988486) (lf 101716973740181)) (node (lf 132506252353741) (lf 139653010145376) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080994218402152652) (lf 1130485979774369812) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 118208171532423) (lf 3195253) (lf 8560117990604973473806) (lf 118208171532423)) (node (lf 417835) (lf 117656066375747) (lf 417835) (lf 417835)) (node (lf 9076798002144061571222) (lf 8265060173910305767468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16309182643) (lf 1130538757541249062) (lf 16309182643) (lf 16309182643))) (node (node (lf 1026915284114751620) (lf 139651063988240) (lf 972874287541846052) (lf 1026915284114751620)) (node (lf 12953559217) (lf 1080976068271767568) (lf 12953559217) (lf 12953559217)) (node (lf 6376054863) (lf 131948912164936) (lf 6376054863) (lf 6376054863)) (node (lf 8389566573) (lf 1044949473161969744) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 548883) (lf 8523620417) (lf 1130538761970434152) (lf 548883)) (node (lf 7046750245) (lf 13691543628) (lf 8560226089090658467876) (lf 7046750245)) (node (lf 125907840311429) (lf 10469621788) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101272273) (lf 954875279510765644) (lf 15101272273) (lf 15101272273))) (node (node (lf 9195012228) (lf 3260711) (lf 9002758780282980319240) (lf 9195012228)) (node (lf 131404458762415) (lf 1008895937332641822) (lf 1044953872617767000) (lf 131404458762415)) (node (lf 130306155323533) (lf 131953610063926) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911047) (lf 1130493675819008012) (lf 16040911047) (lf 16040911047))) (node (node (lf 1224988445433233416) (lf 3375445) (lf 8707610877302113878028) (lf 1224988445433233416)) (node (lf 65424767508503) (lf 963875884313002048) (lf 9003074071839315427408) (lf 65424767508503)) (node (lf 102762974726248130400632900) (lf 1008892084881047580) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058031) (lf 138000521674774) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85837127663780156267462668) (lf 3506557) (lf 792724803814735892) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 11543085072) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 954858786836348974) (lf 1007709) (lf 1007709)) (node (lf 69826975031351) (lf 135251742646390) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 8707493781512778776584) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 16107462768) (lf 936845490657034278) (lf 11745452171)) (node (lf 126457193447558) (lf 117658348077086) (lf 126457193447558) (lf 126457193447558)) (node (lf 1876131) (lf 1144030862041382996) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3424565) (lf 8560117987306438590472) (lf 1155085)) (node (lf 131953275027628) (lf 1008900880973791267) (lf 9002902921859335503928) (lf 131953275027628)) (node (lf 100948774286038799349235726) (lf 15033172040) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 1130533258238197772) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004465171) (lf 3539291) (lf 8707836057283482812428) (lf 29139004465171)) (node (lf 135802102669479) (lf 139646433034307) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 810734802667208734) (lf 1761367) (lf 1761367)) (node (lf 7584194665) (lf 882795697320525860) (lf 7584194665) (lf 7584194665))) (node (node (lf 15100797085) (lf 86865915133968) (lf 792724803948953622) (lf 15100797085)) (node (lf 1564735) (lf 1080949679992307728) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 9371954894725486215220) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 1130538758749208632) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 9002677715489687502856) (lf 11074117765)) (node (lf 97318390243469) (lf 864780749122306076) (lf 7969930279830390702118) (lf 97318390243469)) (node (lf 57730333745221) (lf 11543740460) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 747682759421771784) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 3440961) (lf 8707754990291166740488) (lf 112710479093893)) (node (lf 1482805) (lf 963865983540813870) (lf 8560226106682844512324) (lf 1482805)) (node (lf 53331750395977) (lf 17046683726) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630988) (lf 1130512367651176462) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 954862087519248530) (lf 3195245) (lf 792724803412082702) (lf 954862087519248530)) (node (lf 3825655861) (lf 123156241842254) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881943) (lf 1080950780309930014) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919587504) (lf 1130511269750145062) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1351717) (lf 5235040272) (lf 792724804888477732) (lf 1351717)) (node (lf 12819292319) (lf 1144014369366392848) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 1008911876090347584) (lf 8389369885) (lf 8389369885)) (node (lf 135256306548920) (lf 936857584546742342) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 10134560903) (lf 3293463) (lf 7674584199774221926408) (lf 10134560903)) (node (lf 61026049810471) (lf 1144000075715338268) (lf 891820490170613828) (lf 61026049810471)) (node (lf 44535388872717) (lf 12080185396) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 972862740790706184) (lf 1892455) (lf 1892455))) (node (node (lf 43433863667727) (lf 3342663) (lf 9003056017858387312648) (lf 43433863667727)) (node (lf 103916265447573) (lf 963870386754863158) (lf 8560262136579375169606) (lf 103916265447573)) (node (lf 16107962577) (lf 6420178592157042720796) (lf 16107962577) (lf 16107962577)) (node (lf 1067481769849749676) (lf 138000521658388) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 963870386419851410) (lf 3342709) (lf 8781532962685419290638) (lf 963870386419851410)) (node (lf 1548459) (lf 123156242071648) (lf 1548459) (lf 1548459)) (node (lf 1777753) (lf 954857687324721196) (lf 1777753) (lf 1777753)) (node (lf 68727329300565) (lf 107763951951940) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3691372583) (lf 10940039198) (lf 1098975077108449316) (lf 3691372583)) (node (lf 581699) (lf 131948912164880) (lf 581699) (lf 581699)) (node (lf 6375989279) (lf 1080980466318344264) (lf 6375989279) (lf 6375989279)) (node (lf 114852565098911132447113276) (lf 1130534362313244752) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204357) (lf 7584096321) (lf 1130537662727225452) (lf 1204357)) (node (lf 3825508361) (lf 1335374) (lf 9076734923155465437220) (lf 3825508361)) (node (lf 1026937276495052932) (lf 131951865233436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942181) (lf 116556554731598) (lf 942181) (lf 942181))) (node (node (lf 1122438) (lf 3244331) (lf 891809492369981448) (lf 1122438)) (node (lf 131403384938639) (lf 1080950779504255006) (lf 1071984266475061352) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 112163071557696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15503777959) (lf 828747552983023628) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225023080250834952) (lf 3408215) (lf 936845488912203788) (lf 1225023080250834952)) (node (lf 93694038668630720082395158) (lf 1080969474624847936) (lf 9076861052532334362712) (lf 93694038668630720082395158)) (node (lf 121510599237781) (lf 1008892086760243228) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144046262788374758) (lf 1130522263792844822) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12684861581) (lf 3441023) (lf 9076626827968315326484) (lf 12684861581)) (node (lf 4094074909) (lf 12885426192) (lf 4094074909) (lf 4094074909)) (node (lf 1007699) (lf 7527091336166825705524) (lf 1007699) (lf 1007699)) (node (lf 13798732086116386258998) (lf 1130512370469748792) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 6789041405042750504968) (lf 2483101701)) (node (lf 59926403915789) (lf 1335420) (lf 1098975077242667046) (lf 59926403915789)) (node (lf 48933166964805) (lf 139648580960286) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 1144037459111149664) (lf 1892515) (lf 1892515))) (node (node (lf 24740152582149) (lf 3408183) (lf 9076626821371245559816) (lf 24740152582149)) (node (lf 1466419) (lf 1080958479508570156) (lf 8707800052675719594040) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 13690847308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 698140415144149006) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981059645553156114) (lf 3473761) (lf 9076861010750892507148) (lf 10182981059645553156114)) (node (lf 135801968418967) (lf 112163272900684) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 864777998195752990) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992464) (lf 1044925283906158628) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15033680028) (lf 98966985670672) (lf 1062946279149895702) (lf 15033680028)) (node (lf 8523358271) (lf 1144001175226662928) (lf 8523358271) (lf 8523358271)) (node (lf 1663131) (lf 100063880216630) (lf 1663131) (lf 1663131)) (node (lf 16577896681) (lf 936856485035114564) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13221798021) (lf 3375377) (lf 7231799291609604079624) (lf 13221798021)) (node (lf 130304007577741) (lf 918823944650850332) (lf 8707908129171172032550) (lf 130304007577741)) (node (lf 48933703852041) (lf 105564793733166) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 828747552714588168) (lf 6778560549) (lf 6778560549))) (node (node (lf 918820095354028164) (lf 3547567) (lf 7969930263337716285448) (lf 918820095354028164)) (node (lf 64325255864357) (lf 95665833664558) (lf 8560262135479863541828) (lf 64325255864357)) (node (lf 62127843418129) (lf 14228095060) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016824881924623227781164) (lf 1044920335231418382) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 47830836371475) (lf 3244399) (lf 9076545759876487626766) (lf 47830836371475)) (node (lf 12416639157) (lf 131954482479182) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 8264952087519248678956) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085497268139327664) (lf 1130522264866586662) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 29140078338053) (lf 123151745310736) (lf 7969741127546529169444) (lf 29140078338053)) (node (lf 17114325151) (lf 1144019866924613648) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 9371954901322555981888) (lf 14832804045) (lf 14832804045)) (node (lf 2056315) (lf 1044943973456347206) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 8781388844198808289288) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 783713201077731358) (lf 1062957276011003972) (lf 11142112669538808283150)) (node (lf 100344237589254090412032012) (lf 117659824472116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047274535) (lf 1062934733338279944) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 3490125) (lf 9076861008551869251592) (lf 96217938911371)) (node (lf 134702322458773) (lf 1008906378532118582) (lf 9003056051943247773766) (lf 134702322458773)) (node (lf 14430150867) (lf 8264852999531353325596) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 1130517865612050452) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 237595) (lf 3252619) (lf 8707800029585975410702) (lf 237595)) (node (lf 1564843) (lf 1144037463741677664) (lf 1564843) (lf 1564843)) (node (lf 53332287332425) (lf 1144008871808827436) (lf 53332287332425) (lf 53332287332425)) (node (lf 13724936101522781667380) (lf 114361021718608) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 56628540203047) (lf 11678277678) (lf 7969822192339821985828) (lf 56628540203047)) (node (lf 1630403) (lf 1144030862041055248) (lf 1630403) (lf 1630403)) (node (lf 15101321375) (lf 117656066375752) (lf 15101321375) (lf 15101321375)) (node (lf 69826975227967) (lf 1130531064315183192) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1130537662861443182) (lf 1204359)) (node (lf 1333122668064718856) (lf 14227767363) (lf 8707908128071660404772) (lf 1333122668064718856)) (node (lf 56630687948871) (lf 95668115193886) (lf 56630687948871) (lf 56630687948871)) (node (lf 942187) (lf 123153624596558) (lf 942187) (lf 942187))) (node (node (lf 2885804043) (lf 3506477) (lf 1062946278210371592) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 1144003926154002462) (lf 7305793459875714990136) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 123158187999296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584161865) (lf 1130512367516958732) (lf 7584161865) (lf 7584161865))) (node (node (lf 10134659219) (lf 3178841) (lf 1098975075497836556) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 105561438314560) (lf 9076897092324469669996) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 783713201413275678) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144046262788341934) (lf 1130534358420930582) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10551960965571011592206) (lf 3178881) (lf 8707908119275567382548) (lf 10551960965571011592206)) (node (lf 8389107741) (lf 14227767312) (lf 8389107741) (lf 8389107741)) (node (lf 1810643) (lf 98961281581108) (lf 1810643) (lf 1810643)) (node (lf 16577880279) (lf 1130522266074546232) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630618117) (lf 3211529) (lf 8707502788712033533960) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 17046986878) (lf 8560118003799113007142) (lf 11068532865973856059404)) (node (lf 57729796874311) (lf 105564659515436) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 1130480481410842632) (lf 1990851) (lf 1990851))) (node (node (lf 42334217805837) (lf 3391803) (lf 8560172030501967134728) (lf 42334217805837)) (node (lf 3691405331) (lf 1144008874291871788) (lf 8707908139066776682552) (lf 3691405331)) (node (lf 62127843434573) (lf 131955086458956) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792478765) (lf 747682759824424974) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525670547) (lf 3195235) (lf 7305586271203111387150) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 1080976068271767619) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907479) (lf 1008893184392675358) (lf 65427317907479) (lf 65427317907479)) (node (lf 132507192074449) (lf 1130534359360454692) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 303139) (lf 107215269134352) (lf 8560172038198548529174) (lf 303139)) (node (lf 4228243487) (lf 94566321848336) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 9371909859828724056118) (lf 6510321741) (lf 6510321741)) (node (lf 16577798329) (lf 1044942876092203076) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2617319431) (lf 3522833) (lf 8559964864919107715080) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 85767142006812) (lf 882806693846089784) (lf 6936768500368374268044)) (node (lf 5302231115) (lf 116559910174766) (lf 5302231115) (lf 5302231115)) (node (lf 15638241445) (lf 882780302010253320) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707908) (lf 3260741) (lf 9002947931467330224136) (lf 918828892453707908)) (node (lf 93089501971846011145191444) (lf 1008905283517022260) (lf 9076843027138708570180) (lf 93089501971846011145191444)) (node (lf 62128917192721) (lf 14362312790) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057823949) (lf 1071941932995690510) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10256777031044682629126) (lf 3457393) (lf 1044931880103510030) (lf 10256777031044682629126)) (node (lf 499755) (lf 963886881576763476) (lf 499755) (lf 499755)) (node (lf 122609976533143) (lf 954857684640268332) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662547) (lf 1130533259983028262) (lf 16443662547) (lf 16443662547))) (node (node (lf 125905692565637) (lf 8322048016) (lf 828759099465728036) (lf 125905692565637)) (node (lf 12953575609) (lf 8322088976) (lf 12953575609) (lf 12953575609)) (node (lf 6510338135) (lf 1080976068271767624) (lf 6510338135) (lf 6510338135)) (node (lf 1007723) (lf 1130534361642156102) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 6789149491433807593480) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 864777994370547742) (lf 1062958375522631750) (lf 11142328850567594819598)) (node (lf 100344827939109294114897932) (lf 139650057355316) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986798663) (lf 1130534357481406472) (lf 7986798663) (lf 7986798663))) (node (node (lf 95667109314694) (lf 3440975) (lf 7674485122781442850828) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 1144014371850010678) (lf 9076861042636729712710) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 8264925057125391384604) (lf 14430134419) (lf 14430134419)) (node (lf 69826438094895) (lf 1062934734143586324) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1286299) (lf 3449251) (lf 8707908115977032499214) (lf 1286299)) (node (lf 1466523) (lf 1144046257687216240) (lf 1466523) (lf 1466523)) (node (lf 1549291054346977352) (lf 8264961095818015064110) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16443662517) (lf 127555161251944) (lf 16443662517) (lf 16443662517))) (node (node (lf 127005338427527) (lf 12215148598) (lf 7305793448880598712356) (lf 127005338427527)) (node (lf 46734412161093) (lf 86871887822876) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1144037459110920264) (lf 1843297) (lf 1843297)) (node (lf 1148555360443547838) (lf 1130534362850115672) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 286725) (lf 8523849793) (lf 1071984265065775208) (lf 286725)) (node (lf 8486322024707295297670) (lf 13087801408) (lf 8560181053094384680996) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 105563585773596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321425) (lf 1080976068271784012) (lf 15101321425) (lf 15101321425))) (node (node (lf 4899020805) (lf 3522847) (lf 8560036922513145774088) (lf 4899020805)) (node (lf 97318524477583) (lf 86866653634590) (lf 1044949474571255888) (lf 97318524477583)) (node (lf 130306155323589) (lf 116560447045686) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257863) (lf 698136016963354636) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 3211601) (lf 8707601870102859120652) (lf 44531361898509)) (node (lf 31339772796951) (lf 105564055650368) (lf 8781695128555888640080) (lf 31339772796951)) (node (lf 48933972254741) (lf 918820091125661724) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735787) (lf 1130538756333289492) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10478164980977407000588) (lf 3416479) (lf 792723704303091732) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 139651063988348) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101272277) (lf 1080959575597367342) (lf 15101272277) (lf 15101272277)) (node (lf 1103514964915290292) (lf 138004682637422) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7305541231908302716936) (lf 1597579)) (node (lf 11745468587) (lf 15033720928) (lf 828759099599945766) (lf 11745468587)) (node (lf 127008023044231) (lf 112160789856286) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925349) (lf 963886876812034132) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3506479) (lf 7305739390291907379208) (lf 13624270987)) (node (lf 132504104607919) (lf 864785697394393132) (lf 7674737348549831868472) (lf 132504104607919)) (node (lf 61028331806735) (lf 639048) (lf 61028331806735) (lf 61028331806735)) (node (lf 1925227) (lf 1044920335097200652) (lf 1925227) (lf 1925227))) (node (node (lf 14161436819) (lf 3391835) (lf 8560181039900245147660) (lf 14161436819)) (node (lf 105015777091751) (lf 13086867528) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 9371729702649489375262) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946257) (lf 138000521789476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14966579351) (lf 1597456) (lf 7305649325995941199894) (lf 14966579351)) (node (lf 12685058205) (lf 17046683664) (lf 12685058205) (lf 12685058205)) (node (lf 1827019) (lf 963869284625989684) (lf 1827019) (lf 1827019)) (node (lf 16577781975) (lf 1071957876786708536) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 8559955857719852957704) (lf 11074084997)) (node (lf 130303739125925) (lf 774708756574732316) (lf 7674737338654227218470) (lf 130303739125925)) (node (lf 48933703852101) (lf 117659287601196) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852597349) (lf 698140414741495816) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093899) (lf 3350935) (lf 7674737322161552801800) (lf 112710479093899)) (node (lf 12282388627) (lf 918829992434565166) (lf 8560181070686570725444) (lf 12282388627)) (node (lf 62128917192783) (lf 15033172046) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792429613) (lf 1130504671069667342) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117110136283269) (lf 3211625) (lf 6789140487533087719438) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 1144026466477916236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 8855446048566051340318) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057660081) (lf 828753594659684379) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1368227) (lf 112161125400592) (lf 8707836062781040951318) (lf 1368227)) (node (lf 12953575583) (lf 98960878764048) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 105561438355520) (lf 6241820701) (lf 6241820701)) (node (lf 15638143161) (lf 1130534361507938372) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 4764917767) (lf 3326229) (lf 6789140484234552836104) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 85770229014556) (lf 1071957878195994680) (lf 8707709976289488437388)) (node (lf 1679437) (lf 139649654702126) (lf 1679437) (lf 1679437)) (node (lf 16443547813) (lf 936833943771676680) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603766799) (lf 3227975) (lf 9002983960264349253640) (lf 25840603766799)) (node (lf 99517816152213) (lf 864791188510081078) (lf 8781587036667273412678) (lf 99517816152213)) (node (lf 15034097868) (lf 16107143280) (lf 15034097868) (lf 15034097868)) (node (lf 1080994218402152620) (lf 1130493676355878932) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118209782210711) (lf 3228021) (lf 8707691943194918322190) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 1144031966183538774) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076770979996205891734) (lf 8855355984270085161004) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056519836713138) (lf 101166881374235) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026919682161262724) (lf 10469269532) (lf 1044931881579905060) (lf 1026919682161262724)) (node (lf 12953526449) (lf 112158508154896) (lf 12953526449) (lf 12953526449)) (node (lf 8523604055) (lf 8322138184) (lf 8523604055) (lf 8523604055)) (node (lf 8389566557) (lf 1130531063778312272) (lf 8389566557) (lf 8389566557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389533793) (lf 1071986464089030764) (lf 77978150488493595035746308)) (node (lf 3825524745) (lf 13690830915) (lf 8707800041680603316260) (lf 3825524745)) (node (lf 1026937276964839618) (lf 116558702215196) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1013431976714764496) (lf 8855446073854818779212) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9195012228) (lf 3309863) (lf 9076545756577952743432) (lf 9195012228)) (node (lf 131403519221903) (lf 1008893184392585246) (lf 1062968271127281752) (lf 131403519221903)) (node (lf 130306960629957) (lf 12214829110) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911015) (lf 1130494775330652172) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389073414974177288) (lf 3391829) (lf 828759097855115276) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 1008911880586788928) (lf 9076861048134287851600) (lf 30239992635415)) (node (lf 102762974726248130400632852) (lf 85770229104668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735727) (lf 1130504671606538262) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10537312397) (lf 3539325) (lf 6789149498030877360148) (lf 10537312397)) (node (lf 4362575901) (lf 11677319184) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 8855446057362144362542) (lf 778315) (lf 778315)) (node (lf 65427854778423) (lf 138005219508342) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1089541) (lf 3350935) (lf 6051171642093026263048) (lf 1089541)) (node (lf 15772016811) (lf 16107044931) (lf 972874287676063782) (lf 15772016811)) (node (lf 1035945575395639430) (lf 123155906297886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925351) (lf 8855446079352376918102) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559947) (lf 3473717) (lf 8707691939896383438856) (lf 15944059559947)) (node (lf 1080969475564880044) (lf 1008900885470511148) (lf 9076689898154307928120) (lf 1080969475564880044)) (node (lf 100949364581849158054887438) (lf 16107044936) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906726059) (lf 1130534357749841932) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509587) (lf 3318163) (lf 8707908114877520871436) (lf 46731190509587)) (node (lf 135802102669463) (lf 139651063988296) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 8264961087021922041886) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129722695761) (lf 891802894427799588) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15101075615) (lf 94568939094032) (lf 8560036930209727168534) (lf 15101075615)) (node (lf 4362592311) (lf 85770228695056) (lf 4362592311) (lf 4362592311)) (node (lf 2056403) (lf 1144013269855338548) (lf 2056403) (lf 2056403)) (node (lf 140204310323383) (lf 891820488761327684) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 6051207670890045292552) (lf 13221601413)) (node (lf 130304007577765) (lf 864776894858919964) (lf 8560226090190170095654) (lf 130304007577765)) (node (lf 48933166948361) (lf 139649520484396) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 1130494775062216712) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3473729) (lf 8781541966586139164680) (lf 112711552835717)) (node (lf 29140480991253) (lf 1008901984982138926) (lf 8707800059272789360708) (lf 29140480991253)) (node (lf 44535388905489) (lf 117661971955796) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016824881924623630630956) (lf 936833944174329870) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954862087049461892) (lf 3244397) (lf 6789149494732342476814) (lf 954862087049461892)) (node (lf 4362543159) (lf 123151745400899) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415303) (lf 9372026940224896368670) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 891803993939427366) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3557138469) (lf 13086867472) (lf 6789149506826970382372) (lf 3557138469)) (node (lf 17114325175) (lf 918839882200645648) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 1080969471202017344) (lf 15101305045) (lf 15101305045)) (node (lf 1108019664322756792) (lf 1130517868967493702) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 11208302727) (lf 3326231) (lf 7969732104954111623176) (lf 11208302727)) (node (lf 61026049810447) (lf 1144021518205829148) (lf 936856486444400708) (lf 61026049810447)) (node (lf 59928820162573) (lf 112162266251316) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449944167) (lf 1130522262853320712) (lf 7449944167) (lf 7449944167))) (node (node (lf 81605370651179753903570950) (lf 3375437) (lf 9076842994153359736840) (lf 81605370651179753903570950)) (node (lf 101716973625493) (lf 963870381587324982) (lf 8707836089169320017990) (lf 101716973625493)) (node (lf 131956429430988) (lf 6641539521041959993372) (lf 131956429430988) (lf 131956429430988)) (node (lf 1080994217999302828) (lf 828747553519894548) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 963870385950048390) (lf 3162487) (lf 7674737325460087685134) (lf 963870385950048390)) (node (lf 1548443) (lf 123153624596547) (lf 1548443) (lf 1548443)) (node (lf 53332287348821) (lf 8855446056262632734764) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329169461) (lf 138001864065092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3154436103) (lf 10603749406) (lf 1107982276363206692) (lf 3154436103)) (node (lf 614467) (lf 8322138128) (lf 614467) (lf 614467)) (node (lf 8523603999) (lf 116556554731592) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 1130537660848177232) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 1729451534465237088) (lf 1108015261108060268) (lf 1335429)) (node (lf 7046897701) (lf 639043) (lf 8560262117887677497380) (lf 7046897701)) (node (lf 8412670172895966150788) (lf 10469998620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876647) (lf 1008923970718318670) (lf 876647) (lf 876647))) (node (node (lf 1122436) (lf 3375405) (lf 936845488643768328) (lf 1122436)) (node (lf 7010555477762724118670) (lf 1080971123556745246) (lf 1099005864239333480) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 12885540928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870068535266164902) (lf 1130504670935449612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3424599) (lf 972874285931233292) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 1080969471201927232) (lf 8781713156148537688168) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 9371954881531346681884) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372026984762366017710) (lf 1130531059885998102) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8117414155484147122316) (lf 3473791) (lf 7674737328758622568468) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 589840) (lf 8389107765) (lf 8389107765)) (node (lf 614427) (lf 8264961099116549947444) (lf 614427) (lf 614427)) (node (lf 13798700558169410289718) (lf 936849887965347896) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 7305550239107557474312) (lf 4630585349)) (node (lf 11068316684945203691532) (lf 1015875) (lf 1107982276497424422) (lf 11068316684945203691532)) (node (lf 57729259987013) (lf 95669054717996) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 1144046255204171888) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3424567) (lf 7305793433487435923464) (lf 24740957921293)) (node (lf 3691421747) (lf 1080971124496269356) (lf 9076734934150581715000) (lf 3691421747)) (node (lf 1712209) (lf 116561923440716) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 738675560569667598) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645083369476) (lf 3490145) (lf 6124994650483552600078) (lf 10182981059645083369476)) (node (lf 105015642742935) (lf 954875276826345539) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 9371810767442782191646) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 1062939682415673380) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 123158188507292) (lf 100066497314832) (lf 1098975076168925206) (lf 123158188507292)) (node (lf 4228309039) (lf 94562832187408) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956932425629850) (lf 963870381587415094) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577896665) (lf 1130517868833275972) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 1105927) (lf 3408145) (lf 7305586267904576503816) (lf 1105927)) (node (lf 103915460010125) (lf 918820090991370268) (lf 9003056034351061729318) (lf 103915460010125)) (node (lf 57729796874249) (lf 11677532206) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 1130504670667014152) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891447050372) (lf 3178821) (lf 8560226073697495678984) (lf 918828891447050372)) (node (lf 64325255864341) (lf 1144009973803499566) (lf 8707836088069808390212) (lf 64325255864341)) (node (lf 62128917192777) (lf 139652204838996) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873101) (lf 1130531059349127182) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47832446984211) (lf 3285391) (lf 828759097989333006) (lf 47832446984211)) (node (lf 12953526455) (lf 10939760718) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 8264961094718503436332) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913395) (lf 1044926383417786406) (lf 7986913395) (lf 7986913395))) (node (node (lf 55528894341157) (lf 131952334995472) (lf 8560036937906308562980) (lf 55528894341157)) (node (lf 1581121) (lf 112155286896656) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 112155421147208) (lf 14832803997) (lf 14832803997)) (node (lf 1024123) (lf 1130531063107223622) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355835527) (lf 3473693) (lf 9002749773083725561864) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 819744752982736926) (lf 936857585956028486) (lf 11142328850567594852390)) (node (lf 100344827885064449117683724) (lf 123157382692916) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986864231) (lf 1130533257969762312) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911367) (lf 3539277) (lf 9003083039456151584776) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 1080963977066709046) (lf 9076843028238220197958) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 9371657643955939688476) (lf 16309199059) (lf 16309199059)) (node (lf 62129856700463) (lf 1130522263658627092) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 253979) (lf 3277175) (lf 9076734911060837531662) (lf 253979)) (node (lf 1564827) (lf 131952335093872) (lf 1564827) (lf 1564827)) (node (lf 12691792317210438565960) (lf 8264952088618760306734) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13724904574675183108148) (lf 138002669371472) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88859811120685952352403462) (lf 11677491246) (lf 8560118002699601379364) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 1080981565829988368) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 1144031961552699464) (lf 17114587351) (lf 17114587351)) (node (lf 115457101795695841518534718) (lf 1062968269717995608) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1108016360619688046) (lf 1335431)) (node (lf 1400875) (lf 14228676692) (lf 9003056033251550101540) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 98966650126366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876611) (lf 1144037459110920270) (lf 876611) (lf 876611))) (node (node (lf 80396297311661228071944203) (lf 3359023) (lf 1071953477465128968) (lf 80396297311661228071944203)) (node (lf 8781505959783715618958) (lf 1144001175226966046) (lf 7674728341350577111096) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 131954281152576) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282160193960349040712) (lf 936833944040112140) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013707411) (lf 3211609) (lf 7674674273965792755724) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 107215269625920) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470204565) (lf 7895990176750040891422) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144045712696983726) (lf 1130537656955863062) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10551960982613777399830) (lf 3211649) (lf 9076861015148939018260) (lf 10551960982613777399830)) (node (lf 12953559221) (lf 14362001424) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 1008905279020580916) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 1044936279022436408) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630683653) (lf 3260681) (lf 8781289765007005958152) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 17046683715) (lf 8707691956389057855526) (lf 90673421238057828838834188)) (node (lf 44535120453641) (lf 11543314476) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990819) (lf 698136016694919176) (lf 1990819) (lf 1990819))) (node (node (lf 81000833945388945089052676) (lf 3440955) (lf 8707745983091911983112) (lf 81000833945388945089052676)) (node (lf 7717969971) (lf 819750800632234030) (lf 9003074058645175894072) (lf 7717969971)) (node (lf 44535523155985) (lf 13691224140) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930661) (lf 1130494775464869902) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136283283) (lf 3228003) (lf 7674521152677973508110) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 1080976073842098252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1080950779504345118) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074417) (lf 1130537657895387172) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 319523) (lf 4832124944) (lf 7674737329858134196246) (lf 319523)) (node (lf 8523341871) (lf 1144008871808172048) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 8855446061760190873654) (lf 8389402717) (lf 8389402717)) (node (lf 16577667257) (lf 1130531062973005892) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 4764803079) (lf 3358995) (lf 8707538817509052563464) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 963856087936163868) (lf 891813893100847160) (lf 8707709976289488486564)) (node (lf 7181295691) (lf 117659421818926) (lf 7181295691) (lf 7181295691)) (node (lf 16443613413) (lf 1130511267736879112) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3293509) (lf 9076734907762302648328) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 1008905279020490804) (lf 9076861041537218084932) (lf 93091568025198314593337380)) (node (lf 101553901283135817486237712) (lf 139652339056726) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057823917) (lf 1130534357884059662) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10256777044238822162438) (lf 3482023) (lf 1062946278613024782) (lf 10256777044238822162438)) (node (lf 516147) (lf 116561319788628) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 1080958476085690412) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 1071947981182058534) (lf 16443662515) (lf 16443662515))) (node (node (lf 125906229436549) (lf 13087244304) (lf 882802294994272292) (lf 125906229436549)) (node (lf 12953575601) (lf 139646433034256) (lf 12953575601) (lf 12953575601)) (node (lf 6510338127) (lf 112158508154952) (lf 6510338127) (lf 6510338127)) (node (lf 2089211) (lf 1130537660177088582) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 7231871349203642138632) (lf 7305658333200028598407)) (node (lf 97318524510375) (lf 86866250981406) (lf 1071965574777389126) (lf 97318524510375)) (node (lf 114912724082885) (lf 105565330604086) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798631) (lf 1098963530357309448) (lf 7986798631) (lf 7986798631))) (node (node (lf 95668115988618) (lf 3457359) (lf 8707502790911056789516) (lf 95668115988618)) (node (lf 9002857884217955877012) (lf 105564055601216) (lf 8560262142076933308496) (lf 9002857884217955877012)) (node (lf 8929188018558074372242) (lf 8264952078723155656732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110621361578709332567834670) (lf 1130533258775068692) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1302683) (lf 3187075) (lf 8781695092272004923406) (lf 1302683)) (node (lf 2056371) (lf 1144046259834699888) (lf 2056371) (lf 2056371)) (node (lf 1549291054346960968) (lf 9371765740242601426990) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16443547861) (lf 138004279984232) (lf 16443547861) (lf 16443547861))) (node (node (lf 819750800901554310) (lf 12214362166) (lf 7674728330355460833316) (lf 819750800901554310)) (node (lf 97926681115943860034904130) (lf 94568469331996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510321753) (lf 131949717749832) (lf 6510321753) (lf 6510321753)) (node (lf 1148555359906676926) (lf 1130537661385048152) (lf 1148555359906676926) (lf 1148555359906676926)))))))
set_option maxRecDepth 524288 in
private def p36793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51de1288245070d51d6497888ea8db23aca36869e8807169c24a40d784aa035c233849323fe00dc20154738022006c322920f0c9209548ff849301ad51c634587b328df18dc38f546d925e252aa35c4a9242115a61f586510a0a10122b3c5670b4a15a2a34c07d2721519e27a8564a8cb141c202545da8ba057a38ec3f30e39518e1f381b2a8c300d40189104a8bf0fb4211815d28bb514c474545b8a6a32aa420c67d0a7e108a1a2c92f10810d0e1a18373068951664ba8850a8af00540088168a8ab00440b5442987ea10a2a29c95710d50c0603b842c85fb0c041b582fca6e701f49b954518a9e10a2a27c6230f2224f44c08970a89b16842cd83cf0ff905c6021808d0036035a0b6c171003a05b2a25c7a527b5512633886470eae1a7c4a2897f12de1e4aa23c1c5009a0782a22c34d06a231fa377c11d02911bae37786270dd5262e4c5889b92be226aa21d443199212fc65e544389aa132c65a5441844209eaa1fc66903d1144e28985b686530284069432586520c941c3543d87960cf2a1dc11d02d5381626584dd09aa3812a1cc11d029d50de0a282faa86b028406b528ba69a0e1c3b182caa5134a249458723250d081e349820688fb0f1423e499b81fa08a40508264918b266c1b388d5118926564ca88b792fa22daa19c0a101a950c60c1817d01a913de27b8766a85f50ac472542d928e50ae4c08964a853028407d542785ca0522a12c1c9045200b2a11c01f0c8150861f68420a83f0fb40348422a83b255c4b4541b85820e1aa0cc0530295505e0e3868f0c815056347806f0405504e4c0883ca823238c4bf883aa79300749e4540f88ae10f4731540d844e0a5a169cfab05a63c12a05c3f300921052a04c6410fc21d842db4e2f80a610525fbce2f17ee132470c540787d6100aa02c97f11c5500e2d185b5092d5006036808ea7ff2e7c5c9815917151d763f0875ca7fb0fac324844908051d763ae85b6a7f704740a547ff88ba16f423a40dd8bf60f543ff40d981b2004c06e53f989a604423d8c7df0bee1ec43fe53f782ee0ef407681a0a7eb0f243ef879b0ff94fce2f993f088fb089c151829c88ef11dc2c5847ca7e31f7c1e487fe8a8b151471ac8311101351e6a588031a8d38ce6708ce31bab200c6724dd19c6637546e888031ba538ce71a8e33100e38c271ac80b102238d29f7cce119c6204464e4151854e1d320a6c14d002a05429f6c1c5008e199c17881e6812f025c0088094a7d701b404a53e980a61042411c00f104620829f3c6b108c910c603d84308abf1f7c3cd87fd0b4a1d9a218c3f50abe1a4421853e587a620029f1c65b081d4f8632e86a4a7bb071c9ee53df87ea4eb29eec32b04094f6e1e7935ea7b3071c34a8202a7af1fc437f53d58a9e10ba9e9c1c7040906460c88148a7a317f40db53cf838e1a2410153cd874606d29e5c1a502d64f2601180faa78f06e42e981b2a78b0b241c353c38baa126a9e0c2c1067d4efe029814e904f209c490857aa77b071c10153a582fa4e92400c7df10014eee143855088570fd421553b987e6071402a802ca6c713d42db496b9946202464f4001801200049b14865930221924a9c97f12a520ae415896a9dbb3b7c76e85b6a76f19a402a8412a76b1d2415853b3838e07fa9b1c13726c615ea9d8c52d0af515460d280fe8857154421553af8d0e4e829d6c551085d265e2838ca890cf06944cb482f905e219a055c18301554eae142827f070d4ea64ab8920a74f029c07d53a58b6e0dc40cb53a387ea10aa9d0c3f508594e461fa9390a73f178c2f68d68a70f0f141f4487da70e21f29cec1970b420e1a9cdc4ad273320cc441499781f6008c0b448ff932e23fa9cbc7df0ffd4e563568714a7271f7c103868f0d2620029c8c69508594e3e3498204a71b071c103538b823a05a29c4cc23035a301a47cc8f9270f264c498413d828604f4016538599d2203c675538387ea10c29c0c1af03622ff29bfc3f50d2a10c29bec1c70d2a081a9bdc3a107d14dae9b58c34909725d44255379932623e24a7c975129d4dde2e88496a6c74d8c43249a192ea26829bac98111b14dce34a8204a6e3253c4ba88da9227264c489491790b624ca419c83311fd22664c38898907320e447c84b2906320c448b536f986a4db6651936b835630629b4c3a126954d9e2bd936591b24d8e4c0891ea6c322b44be8874a653188c99488d6a6bf1f7c3fd535d91b226044a3535b82fe060c07d53598d5a1b9a9abc68b0e294d561138298a6a718c431b8714a6a31894313871492bb20cc4ae534f86f60a829a6c1c903960e1a41bc58b10ba12c441b8902a697089c1314889875e22229a4c83310b20442439c8cb10b7261c4394835906a216a9a3c8cb1157261c455534587ee0fe42db49c1938a2704016534389e615129a0c0cf03b2099299fc3f50d1a4cf603d842ca6771b0c11e533985824cde11383a5070d24ee0ba85cd0311222615b83188e3b199420a471b92fe2222080c71b0c5e1c7207fc0ff00360402469c83711a522a641b88a8903f207c49d8622932f257c4cb533584f6265c452c95f1149227e4c9889ea66713d42924985930e2612998c06b01f54cbe464932d932621f2995c999110b24e4442499193262642994c97f12754c9e41a8878a64b05d405b818b26470444990c873130e215a98fc4610929) (ReplayFast.packedGroup 6 0x91490a9493061a5172122d189229247cc9028f331e621ed4122921305fa484416b84a918e11e66902920b20da1e6449092150f6a21a49094795a3e61e5403c89688f2b47cc1f6805723521eec3e09215242619f429f830d10821d5c46f43398f2a5212122c6890e7e0a2415882ad04020f9412283389b0719e4254942092cb18dc38c4959a40a46a4905853500ae007c008801b00ea452408291e3220a52840c780d304a209544ac92150ace524c18688e91b66255c0fc886b1b06039c0b04959a41e1a247998f310f6a0ce490982010fca0a2423e8db5069e371a490c30d12b121a629a83ed292215ec48f8921123a26044ab897f12ca23a441f88690846022c3088619000a1ddc1a6815e8f33196c32c91ff0f32484a491c3eb124510862108095812a41b22bbc1c726e514ae40285768a4f149c2ce852a9247141c01f857b123e248c4c0892f11b225e420286150f2d51661d0825ca7970fcc20a53c781e2516447353b18c4e1c624b7c04501191c06021808e885f25fc4344421a41a10849d7920500be10bc32193b124161c043de87c3242a484ca4085330ca2238c8ff897f07e62474a48857a8e0347cc4b791f3240a017c042820f23a61c048f153b1885e190c3e087c7242647cc3258651241e47fc249896fa20a52a44b4c20f23a5124e1f9804f0925237e47588df0f2d1e5628c851b296a47fa217c083010a25bc3e387bd0f86482c90a9213279648148f194ad23a61e548d4842f220a04148a483e7278d10be042896f0f8e482c3e1921301064f2c90289690f7a48548f194ad23a61e548d48757085e482c1f3835b29460b348c485090eed25a64b4896512ae260446e891f27611e5633f853706261e52217c7bd242a1f1c90587c3242652b48e9867f0d0e0fd418187950a5a10baa56c687038e4f74a3f82052352484418185370cee1e529e5c7bd242a1f0c90987c72416520429988e511c626044bf88d9123a15a42bd91ff07e6196ca48496f810a020c8f9820f23a6478c34494a9220a1c04a5647958eae1e5c4b8896f130225fc46c891d27611c0634481c7040a0c0ca3f9211279e09fc14287010cf2239447588e3130224bc4bf88d912f224749e5920b297e48542998794a97f3ccc79887b506660cec19c921328ee46a41f28569056614d48ff86a30af60fcca4853cb8f761f0490a92130fe21d5c3c953c7834a4f2c0dc93c70aba183aa51c04b031e4fec0d981bb0b9e069c30747958fe21e529d8d3b10ad2528aa5ed149020a4412a5dc8d90a0e260448f857ea9731aa436853298d524ca2a5bc11902bd52be0c781b2a9571a1c9ef54a9820a478c8a4948d850e4f3aa44c6330c6a00b2a3ad47511d5124e24984128923124424285b68aab15542db53d587ea1a149ea4701a8fe522490886792841108690687010c221854321948d242a108490794ab23e61f1ca57920b23a60174a5486870d06481490894810a661fc4a5b54a9a952478a210c64b24261f0c8f9820f23a61a249d78421240952de47588df0f2152d63289212a9671e6c320549380be520219cc33306720e1a380d20d0e02195c8f1874529264814a58c6870d49524e380948d242a52ac8f994af23a619fc02e87c324261d5c3e3920b290214cca4988eb0d0624bc90889790fe21e42a49c701291a52ac8f994af23a6485433f805d0f86484c3ab87c72416520429988eb125e25e4a498790a95f1f1c9059215038e1a2410293dd060646a44ac94ada74248123ccc05b0f31256633e8958a957195c10791d323c61a24a54c7450d49523634287bd23e6083c21091d3240a071ca468204a94f231c4bd54a5930224f431148df925e25e2415c82b11bd52764bf896e8e034ebc3805439907a022a3ccc0370ad21dce3cc808a8e03483c90283ed0e0219b434486830d0a474c9089215037e083c35491f30f8e1f0c90592130a661fc43ab944e8e03017c380920b084247cc3de87c3293a485490991d30cfa520429987570fca23944758981125e25944bc87710ee61e5c28085050a120b3418991ff231246a402994388843017c1f6820f23a6478c0e3820328fe09a4a4482872422452433c842111c6239c4bf897510762144045800301e11c0602f83ed0f761f1c90a91f30cfa083c8e991e3038e080ca3f82692912484421086a90e01528e32d91fe92b3017c1f6853512b2108a050c0a101f95286025818f01460914069549fa20a012c0c7814aa93b017c1f681c70d124f7410291a906060cb490a88410a7e256647188e912fe255c41d886b011600140af470191d624bc4ac87250e014ec634383f5085e4ec4a48c5012921526e1968204a9330fac01b8404a92f1ab438c54958e6e1a0c38c54938fde1fc490893958e6e4e52717c3f31c5d5246282850923fe38bc8c4548f90b621faa09c22f070d1e66a0988d88f2b1e6430c8794a91b1a1c1fa87ab085d522e01b8568a91351fc143921109524522a43c68927b952162808519080a47faa41c18f00964feaa40c3ed0cfa14cc211547f85124f3aa3ed47d012e41b2a3ed20f00ae086c109808923e6478c8e983e700f201f48d4920528fa51fc33983ed0d3e25144bf88e310821efc90a547f80fa481433983ed00f246a402b920b0a6a51b4211547d8e421c8c1588289242151ee00880210cca145c20a5479831e004400e85190295)) (q (ReplayFast.packedGroup 6 0x4524045947d000609a4144946b01e1045e005906d240a111410991d3038e086c8f991e305ca159c19593dd03fe1a3c9d640e1801641b4079821323a6071c10d91f323c6153414291890016481433983ed20da1114079852d0846238c4bf883b11ca260446c80e101ae022c01b946128f247fa070c00b240a19cc1f6906d088a03cc296842311d2255c43588e712ea214410991d3038e478c0708003000a02140af8303040a07fc3478269050e48448a484a901e10386836800b050a4624902867307da1114079852d084623a44ab886b11c625fc41d88e51302236410991d323c60ce4070808b022e05848a48105293d058629681c7050e07fc181886902c10a1600592050ce60fb4836844501e614b421188e312fe247441d88e51302236410991d3038e086c8f991e300660a14905945d011647fc1f980d705ca159c19593dd0af607fc3128501050e105206bc00b20da084c06b91d2850b41b400580f30426474c0e3821b23e6478c142854da35215342a9832b00f248549ee81ff0d1e0a1c9f292112292481425487f119990a1683680330016481433983ed088a03cc296842311c625fc41d88e51302236410991d30232022c07080d7802201d406b94bc81c3002c902867307da41b422280f30a5a108c474895710d6057c181945f11c625fc41d808b11ca2604410821323a6071c8f1820503fe1a3c1439211229212a40708a13001d03ce005906d240a111410991d3038e086c8f991e328ca0cac03c820503fe1a3c143920f2422452447384a912ea21448f1800b20da084c8e98079038e086c8f9832b03fe0a1c8a4828504d23ccc798816d02de06640118015024603cc9d58105220a51dc0ca80d2a8cb002c8369205088a46a4a329474a8fb071c196869304015196836800b235248142228cab28ca14fc90a5475a8b6482aa39c1c7040a080c19093aaa8cb002c836821b0f7e47ca172c1c705c951463489450921f261c487545d87d61924a32487390e60f62906c3ed241914763ae85b7024a13fa289c51d0a254eb61439211229212a46535373874e06ea909c50b080b0fac202420780f2071c19d8206a41f0a1c14491491b06484206bd1e320da002c00d947301ae51f2212c1c70849483629a84229c5f017471781c723a538be02e805b23a646a4212c32b26e50b96349949a848b0fd434a93ac812b01f49bf400b812a483434383f51c5e0b9490687c324261ef490a8757084a19fc3e3920b012a019429b83130f2e25ec463886f296e4624005906d00e225ba005d1e305ca48343de9215084a0c4c33f80650f86484c3ab87c7241614dc3cb897b118e21bc04a8687048a113c8ff815f0cb60034352873f0e8a4844907864b001515562ad8554a78f224431188c712854cf603d94aa8a2314442db4e2fa67a46a2212d20d012a1a1c1fa842523a525e635d8770885b175429242e5812a483434383f505ca01c421642e592f20b948e94415a2921054082804f220925e690680950ff71a1c1fa842580fa10b2005c67700150256122920d240a0fb404a805712f241b4036806f00d646a48e991490d021fec8f987c70f7a1f0c9059215242610d429a83130eae47fc3cb865b12ee255c4748425095248448f18dc78d0636d639f86a48ff7481404a897920da01bc8e98681037e01ac8a4806d2352015c1f6920d061236d434186852422485413984a90a7e1fea6dac09512f241b403791d300da46a418492050d0206fc035914900ae0fb4122920d1b6a482c21a853523fe478c32d86a50e7e484413984a90ff536d604a897920da01bc8e9806d23520c249028681037e01ac8a4805707da48343dd87c1242a484c29f87570f2e25dc4ab88e9111a10940fb84a904d248448f1873f18eb4ec43524979812a00440109205048a48342218439241647fc3e387bb0f82196c4ac841523e64854909918905fa160c16b820f18ea474c29f8079235125364c0894c812b4814122920d012a1f1c4bc4095a40a02546da47fb83ee51d42124095a40a48343dd87c10ff602525e5c6510a161dda3fdd21323e60914906843923fe25648c482fd05ae478c10791d3242a09149068f3328fe4f3c90882850fe21fec0448bca909b25fc426495592ea25526dac24512f3482c21a91ff088622ec83649598cb61e5249ec1a502d522ee024808e8f2b14647174421932622ec1b3400b8d521e5c4b8897b1302231c49e886f0c46002c0af4245a41a108402b824500fa01ec038807723a646a48369149037e1e543e387bd0f86482c90a9213062619fc29b87570f2e25dc4bd8957118e223441f886f03ee057c0b0800501ce022a46fc3e705651e5603e91d300e20b96836820f23e509162108057241a481412282e500da01bc8d491d30d021f1c3de87c324164854909853529021d5c18988de8f230464283803f026d0b969068421048a48147998f3120da1e548e986810f8e1ef43e1920b242a484ca4985330eae23ac471892f12fe25e448e87970f220c0c3f8921123c61cfc4ac918907ce0d6c17282ed05620a344b4c283070d2566284857a92430e9417f4869833203fa3cac245240a01e48d4879524161ef42b3945a8f3312a49e38d828f2b1f1c122c09723e641b44b491f320da48143ca920b00ae007c010807900ea46a48a48799020a478c8828959240a14d48f991890232) (q (ReplayFast.packedGroup 6 0x360c47288e926ea4ea40ca8109261e13843e387c3262a4c7429a85690af64b7c28084890821138604b90f5087e10e4a63419580b2537204cc09721ea095c912820b24b64a6c10c9319042a4b0401a809721ea474c8c18059263653841f094a7032a0acc13480d301b21c843a4809908ce4c3c08484a709c2538e2fe81baa9c31a2480c901728e64c6c8e9918300fa4bf404b90f500b2537c9878109087e5372a6fc74911bd095e04b90f529c24b0412b925b0426537aa70c09721ea086ca6fd29b26320934a674257a032405c94d8257049a0794a2386250c4e0b8ca3993ab003608041188327070d53766c19411a822022a12bc2eb04ad536e02381e4a9b3199c0f354d780de127aa6ac59b0ac9534e31293a0a9a30e949a554cf8cba0792a66c5070809532e023940084af095c0f054c989762e6aa63d30f25be196c49654c580860ce2a61c04704c15306344865d27a64ef40f3887903c952fe33481e6a97b0dd413154bb8e921a92a5ac66903c952b612681e4a95701c49d754a9930e14d4413c82711d1529e1f382aaa947011c0f054a180d6127a28dc51b029d527e14780fca8d70a3c050449f808e023224cc4990b3e127a9c6c03f28d5250e14a868f2719145614a89428a231454288520d8c9252144ba498780ce4832492c7570ad21e5c49288dc920f119c372490587860fa226fc03d08da137c483890526ea50144c3549b8d264ef2a49c22f0c81524629b8796a91b251c34f54878d66028e0518230a90b4d7434f547f8c9251b4a1053fd88d64ff2a3cd3fd0e3a137aa3ac5070af551ae2838400a8cb09a415654618bea183aa2fc5d10c1d51761e78386a87f17f40da542784aa1cec156457da90214cc2be54158c02000a9fbc6450e5e1a7a9f4c06d287515f647493a90af94f9e1798520a7cb52ec46a53e38a1215fa0aac15510454f7e0c7850102994f762e88494825304fc0944975807a25d29c9c6510809242e8f2853723dd138627080f090a7012432d841289c31384429890aa7130124798533b8b4a183a4afc95f23b9242603789568e3b242446d451f8a3e1c72992c071274548560388940a29317ec0d44a138be6183a4c9c4630155261ea038611284126063e0852892ff207446b4485814a121490a497d8ce650824bbc68d270525d623693fc92c31f4c3ad87d092bf479c10891cc92af0a244a1c68f2779250634393828a3b4d1428e493f87324c92471c04b11c524e6221945a90cf01cc4334937838e4e4a497c39b267524b61f9914890830fb44204929823e509a3ffc4bb0ffd249e9c09388831305d40c4419b82ee066a0d0c17703411fb63eb87ec831705d40c5418d82ea06320c3c175030d0ffe1f583fe88030fac200440787d6101a444c34b1111068e0bb81a2833f05dc0cf419d82ee06720fbc1bf03ed108e1f684228fef1f643fb441f87da107a46ac44d1425221e46a888690f7235443d485d91aa2172480c939126d23d649c8900918f24e447a482d918e20b2429c8c710a5210e4638842905324bc41448eb925e23aa436c92f10d923ce4af88f29127257c449485992be2162422c97d108922b64be88ac912b261c44a485f930e217a412c987104923c64c388f0917b264c45e411b9326046a04fc993013d22ce4c988b2924b255c4bb422592ea0892484c975121121264c08848903b25fc40e475992c21d62311c9430c45230e4a08622918324fc3114599925a166245fc9290b3122f64928598912b249c2cc436791860d9a431c8bf06cd2186460836690bf22f41b34225912a089208dc85f02352116431811a904b218408d409f908a027a007c825001d207640e800e905320a4007482d905a003a9dbc6370dcd4eb63408069094a50829c7c68d0851360e0318d82a6fb01b438053658886524a180c3f506014ce60e2943e89ef1f8427b521587ee4f9a908c5ed27ed483e1f993e8885701ec215520b87e64f8a902c07927b947fe03d93dea3e71a249f04129830204a23b3c7e10ecd08c60e482308ff31f7c3fc47fd8fbe1ff2100c1c7040111961fb8464832f05f40cb41e9838a07a20f3c1c503cd078e0e281e283cb07140f2441187e6104220bc3f3082d1ad63f186b48597072c16544ff87f213fa0f0c1c503c106a60bf81a888270fcc209440f87e6103a005c0790015478e03c9486a3a701d4a4647b1879e1ec206ec7df01b946a603e937ca3130fcc9db51498912104a882c37b06ea0cfa133c4f50ac1080e03781c7050e080a130c26106da099a836c56926ca15fa799c19901f524ae391869e852316641b3829112553cc6038808e9c5f01c49d04a13807e5172471c18f0292236601180d291231a349d044938cc2124a43cc3cb26710a4e43c8367052324e4461420580de071ca0a868f05220a4c102486f80de0b92435c8c7112121a61e881b890a3118c24d4821808a5002102c2050a9b0c841c3441580de25ba070c31301c10ce6035808e850b01ac046801301f907fe024940082c301b40b780150119045e2fb93e481e71a2c356864081c3057c3cb94a710dd035e03780928017071c19d938e8007025c005906d043647cc001805f1c5e4812001c00b20da084c8e9946901c2002c902867307da41b422280f30a5a108c473897510a2238c4bf883b11ca260446c821323a6086c8f991e3022e01e403a80d70ace) (ReplayFast.packedGroup 6 0x230aa8ec6df0db21902a8dc4190ac154661fd8520aa2f169c24d55158cc24f2aa89c5ad0935544645b8880aa1f1994209550d8d1e0802a85c075053954261059230922321ec48855078bda03b40d1550584ba540e33181e6aa0313d42b154ff83da0c5a0c6c5cd0319539622e84b0849309241c382cb0c525392a7ec8a5117153ee9cc84b0a9f30adc0f6898990c2229413b48c58fb21e3415b88c491631a44214418d856e0e5c3b7813105c222c44569327131206343f680ad0d6e098aa7bc5ed02b2106c9cd81a2a9eb0dec12f54f386ea097aa78c58f08f1231646287f6a9df0adc210423f85a208faa76d4e708e9170e1c985c3017a04c40c654eba6a2467aa74c8a91205539e4798876931b231c4c6531980a24c62a72c6370dc9441e02881e0a05b40b488382152245538641984aca9bf19740f154dd80f64e8a9fcc0bb01ce06849fc94db90b2220aa60c507007e4d9c202549f97362e3c0768b8aa7271974a6d429189e60a4298ec11f0595250e03a8942a63304840a452c184f62294430529b87aa17ec3fe525b8be61ff2912c077112143d628593928e0b20cc45f457f8cd224b204cc57f0132025c87a851524b6082c38292248a2b01d428a47058afe026404b90f5041e084c960931925361974147873f0e0a079c1ac82b08e0b15fc04c80130022527a2bfc09721ea055492d857f04161c1402892248e0b15fc0aa925b012e43d4105820f0426489496087052631259631889648aff025c87a857f25820554107925aa62b199c0f1530f8cd201540f252fd809a07928cfc6830d49460e32d86a4a26b09a4158457f812e43d48cf815524b615fc1099318a03319a497e483f87ce18340dc457f82aa496c04b90f50afe082c912457f81321a0c04b90f50066460c02c865d253653743e387c3262a4c742849019011620fc9d4857f0c0252ec9875019812e43d40828109226a4c3c12694de82ab055494d475f80a21c1230dc387083f1d7c1654417922a1502125c66900aa105a0aac0990d1e025c87a9019202e0a249de8201003600440aa873f2632086c10c92c1244a0c9c19094e5070e090c359823082ab0264144868f27620264144868f277a0044100809721ea026480c901729824b0410a922503ca079c125824305820e1c1e7810081df508420f80ef0c360552a60c3570561529e14382aca8e70474177814e8aa309a42a8535d80a20bd4a6c531b85e2079a97ec0552795152e9ae94068a93152c2a485b681430a1c05052df8c1a0f9c0dd52138c1a16228e5c65b1259147e029851e925b013c4964f3388f223cc45f488d8a5a4e0a382c65d0e070bbc0f346178e06185c38243e180f64eba1edc68706010a2e23086b484a30b041a0415b8c1a13b204cd31b012e43d480c90170132004401783db26320a2c0ad9135009e013402592df244a467c10582150caa496c94d92c10d12474ca39918307c2094402c8323261e0424045883d26ea1014a66850b262a1f0498e43238e920aca145c011002a004c04b90f525360c8c96f844b05161d249874323812e43d432d93b929ba489410a92c08517025c87a8439089e4bf498a86870f8e1a94960865d042a48920add29b07b64c640178011012e43d4909925b041619ec10792252582015496f815b2426496c04b90f500ba1f1c98a808b107a4dd42b487c32639056e04b90f504164894028919f0cba083c960805d002200540099019202e042c082930f23060f9c3a493b5056609a4145822703b2092c1c386a50c620b2c181832303ee472c446811928a63ccc0ad5213812e43d48e993cf230609a402c809b020a1e649d792fc87b700bc0088013012e43d4109821924b64a6c912805500a2013496f919f226a11441ed92fd012e43d4a539183050e03f21edc649012e43d42288219244a4a6c10d92c10426496c80c901729c21a548c1947300b2041412582eb0116078c41e866726ea484c98e4099a636025c87a9019202e026489a83db29d24894a6093190426086c222925b25824a6ca7392fca98353a4912809721ea406480b865d29d64b04107929b24b653048f9807d29d953ae94d94dda9d65372a76c74925fa10fc98754eb812e43d4221845525fa4c3c34394baa9d3025c87a82190416085498c925b258253a43fd92fca9d3025c87a844329bb1f1c98a53e380f253021edc09721ea00c480c901729ba4bf41ed918300b20414045883d10924f8c98c82130436086492d92c125364894a73c07d0d2a51cca72c24b05d607829f1c09721ea041404d93e3244a082c3fd925aa7c71a1c04b90f5006219740f282330182119c20992df08da4c3c352874925350f6e04b90f50062538498c83db25364c3c8e9810b24b6082c02e820f244a022c960865d107e079c9d482ef05e2467c98e87c7262a18049f154e180ee025c87a821324b64a6c14393d8a9bb025c87a9019202e138498794a723060f6c98c82130436086492d92c12536489403a828727664ef419083270c4a079c0f282eb298f090c1c343db812e43d480c90172536474c92d820b041e4894960865d03ce0794125824305c60e1c14583db2769529e01881050329138633c805f0062128c0858257a822508204cd31b012e43d480c901704ae489410c820b042a00d498c925b25364b048e991e30d12460c8e5809904a251cc03e92fd09c2)))) (q (q (ReplayFast.packedGroup 6 0x1240228f6d11aa3baa3ccc03b1efa3a440bf8f790f322f8c7b886731bb6394402480471eda3c9421b8217041a562c7b48f411eea21bc4ba95831f1a235c785940500ce14fc2114ddb843611141098f691e820b947c6805f005e05fc5ae95831e163426a08884097c700ec7be8be31a1239425f1c79900763df40238f25041a2f8a684c21317c74e447a04b5d82fa05fc08595891ee92b1e02f805d00b63dc47a084251e151e663cc958b1ef12a96330848708251e6601d8f7d0302060c3cc802d038a071c792820d1e811e667ba803b1efa3a442da85a307e63db424b844908da2c8a01dce910b6a06042d181830f3200ec01683f307ea3db47b88aa51eea125c236843316452a963cc894114960912551cf7907ea3dc41f98f6d0b56168c2d887c30f7a3e242908f8d0ac214142998b5c94971d0c374c6570d4900ee122865707020dbc0e2863b04ba00ec3a186e6807700ec7bc836f0702071412e863b038e1e6412286571d2216d42d583770b463dd45258f6d092e11b437487371f0a0a649cb8ac7168e1bf45994a4b838a3c941b7817d06fa256477593cb0a2e3e2417f82db14962a9405b89b4807756543cc8941048a195c01d843b2b0100ee2b68aa31ca23a440e28f250076071c7a08799048a195c5f188d704123da46848f6d0ad21f0c7c44d098b4616c43e193cb12de14925f1c1c71e8201a434081c51e4a06040bf9405130e52042118f0b1f1a14b40b9832f04123da2551c1c51e4a071c1058f40928306040c194888f330914748894117c634246ed8e511eda3de422787430cae1e643524a5984e63d023ccc38106ee1a0c34486871f0a3d0414c8f7100ba29645518ec1013609cc3cc4ddb92823db45f18e511a123de42278e911eea500c2368f751ef216ac2d1860f0c02376a684cbe31ca225047b682451a123dd42258e9108da042ca018bd69b2b1fc46f04d098cae1d0c3e386a51ed21a241078f4097c725041228657008a2f8c7bc8d090e861a9434194529a1309144a08be31ef23db40238f25008a0dbc1c0825d1d223dd4a01846d1882073c6848f7108663292684c36f06ee0df499e93d50f8e3c2c1a08f8d1ed20bdc1868d9497c73db402380451dd60dbc1c0825d1d2205f42d185b10ada141c2918deb1eea500c2368c411a1202dc5f14deb8ada195c2d585b10e861a9434386851ee23e342b084350a6637aaac2c6890d4956067ba957d8e861a92a29cf851dd63db41b785ab06ee168c1be85b10f821eec3e38f890a524e5c7c68f6905f6142c3f882d71b49250602a804900a63c9472889411dd529660c1817f020a56024a0c5ab0b6208541058f691e820b948f1868927a63e34785830300b61f1c7bc85650a6e52dca2988e926ca25047b8424587020dbc1318a591f023a441228f6d00aa01247928e512afa086410a8f7d0f8e3da2abec0491ca23de402a8f25046a16ac2d88219042a082c7be8f691e820b948f18f8d0aca561478542459d223e0452c85b50b4616c41fd864d08e61274abe82351e4a014477582451ef2148c2838cb6848b011c728802f048a114421c95951ef90916a0388e1108605f460580b70116017c02e805b1ee23d041228f0aaafb168c2da83fb093a3a447c0836f0702098cabe5595a75e3dc2ac9d58b1fed56469ad8ed8ab1f562c7f4558d88663982ac5c17d02fe562630681b4ab0f11cc2289406ab0b14dc6234f2d9e5a01540248e4a9e5b396c0238f2cab070caca2b557d88e63102abdc54f068129661b7838104c655f452c4aa3830605fc0814a5994b20dbc1c082630b6a06041bb85a3030605fc7c08e911f0a3c94abd8235093a0fcc01681c705323d0455182732b03040c7604a5986de0e0413185b50302168c0c18f811d222964792957b093612741f9802d038e3d0431a862d041a3df439e86a4aaf73c9411a8181030655ec2398f6d07e600b43168412aaff082c7284a599d223e041b7838104c616d40c0817d0b46060c0e293b9005a12747b684731556296405b89c8aafb06040c181e5038a18ac016557b8302060c5548aab00593a66abd846f08d63a62abdce9f08e63ed2551c18103062a8c550802c904f14cc4139480aaf30bc40f15577817a062aabac6d70dba1902ab9c4bb0b7a02f40c594e72acd55c6330865f0a41233645b88ccaadf1f8c35885b6aadb07240e3829683d30bd40f4556b845a0a72ab4c3f307ee1252ab3c5bd2a4524662568833123155962e0955caac7022408a55618cca147c9e5955f819a065a120c5ad0b4e159211dc24106ba08eaaaec399016e062aaadc4ed0931556696690d708724b8aaabd25d24c2113c8485555871a54a290ed073243a084c8ec41e98cce07a2aa9c3d3053f1e8c2fb87fc85370a7c1ba829aaa9b1c3caa6555191a61662aa7c5f32a9b0f4c9cb554b81da552637e827aaa8f49a498a91dca66b1bf499a87f6aa8b1a4c10042e18ede0b82aa1c59d0ac9068e2f783c10f1a068aaa0c075276554fe05e823caa7b22b416f54e98cc60792995c27b29d212c22e1c3990b861dbc43d898f2a4d068e0ac87f72656068aa9dc421112e08e2a9cd53104f554de33181e2aa6b1e943fe55338fb21f5c7015531910a229aa97c1ed04e954b61b282deaa57227c13d5529844208f2a93c6cb0b921fb2a92c70f2895548e22e8478aa4307e4a1e551f9052) (ReplayFast.packedGroup 6 0x1c4036958b1fb23c647fb856328b5213e0bf817d109e25fc7ad80bf1fd2086c10a90031e6e1d248f9497f92fe26fe0bf817d28c525fe1078fa2825f03bc0088021025e39d4228843920063f646848f5b04ae1a1c05f8fe91f0222ee32e94ba825f03bc0388fd9086a36d2077c0bf1fd204bc80190131f8203bc226959281df22ec755812f2006404c7e080ef26b63b6404d8649007a0fac2d185b5093a0e041b7817d138239d40828bb7175226fc132805103b23bf45e38131025a101402c897e938303bc8098fc10b4616d445d849d1d5602fc7f4838106de05f42d8958b008a011c7fb85231dfa09942838d051bb202f46ae40efa6b6404c7e088bb1d5604bc801838103020dbc0c18ed9138210dc2288fd91cea0fd4448802d01de099455049c191763aac0c08183138204140478e7495433b640e38f5b070205f41bb900f054209cc4d88a49949202dc5505013a02e39d4809808ea02f56440c1818107e6404c01681c71eb622ec755812f20060e041bb80df020a27042228fd91122403c15082731361404e0c1818127723cdc09790030092086473a4db59fee02fcac748bb825e400c0be81831f0236d4069824d1e6e086445d4db58086013473a82191e6d22ee3808e74848b0e041b7817d0306035406c804d04bd04be05f8fe9048a04bc73a93af1fb216ac1bb935b1db212a480786830e7a53ac352865d0ffa3cdc3de82151f4520ee21c942084af082c79b42459f0202fc7f48749025e39d49d78fd926b613a412291cb1f8210e465342458e9216d41c0818106de0ddc2d18183093a4ee432d94bb04ca1a0c344819585420ab2097c5b50b461c0412287491176127427440bf812e39d441d8f81025e3b6473a8059021202fc79b80351fb2129421f81951f46095c33c86810cfa403c7ad9017051251f20cac1951ce934260c08183038e01f40164be180860352427d4631f45065605f8194907702fc79b820b04323d6c3fd9002825f02fc79b935b00d639d403a812e82ab0a3c07f40f18b6a05f42d1818301b2034c0278494817f02fc75584b701e209347c040f1809a16d40be85a30306036ca5a8494817f02b405f8ed901e220ec4278f5a81e305540788e75096e16d42d180ad0936112cace483b81e239d402e81eb0062042c05f8ed9041e56547d18be100ee01cc7ec8f19011620eca0288410f7a405a5f0c0bf2b2105560788e751e6e055410c9002909f060c0bf8075048a0a1c07c484d850e560a0aac0bf1db202b40aa8f5b23a601d401d41559e6e03c41058e74825f082c7ad40f1817e560476c40ef8302060c9c840bf817e39d407784a7094a403c7ec868d1c5d03be08384b70b6a168c056849b07020dbc0be80ef1f822eac8c4826481df11b45f040bf820e12dc2da85a3015a126c1c0836f02fa36d405f803b04c601f4acc8fd8817f36d40188059020e026c25b85b50b4602b424d81551f4603bc80784a701e24dd4424819523123f041f5846d08962cc4a0380bf018219440978233202607a477e4195842a3cda077cdb50062041c04d80ad2b360a2402c8957177201e47ec8f1907da1294045883d1076501442680ee82ab02b40838db50062055480794691fb210fc0ca415580b2566c3478289240a2ee4a3e8f191fb234240aa40f191ca213c02c84a701e209a45dc8fd9087e360aaced1891f81566e25b85b50b46126c21f8457089611547ec90031f823fdc32d8413241600442c189769b6b3d6c06f838106ee083caca820b1f463e0479b865d1b6a566c6e382a118b5566e25b85ab06ee168c139900f0e7e1ef43e3860f0ffa3fdc30083e71ba136d625384a5201e3f643468db4ab3312945d555978bde0682acacf5b0426400aac4d4cf28211c7638e9406ab07060c0bf807502055606035935aa9130a6407f53d99efa11147b84fb988a211647dc4bb980fa4f625d5cbab177202f45f05453a8a6522408281071ccd522671d81091d3d514e71f8e8702163b3a765c5b50b56168c2d88ecf1dba128c765543982fa05fc0d954119e82084c7be53e782fa05fc0da4f79803e00843418fd09a3f196c5aec73d233d24e601d83810b560ddc2d8817f1d2224e47608105020e39447ba806d00de01c4ac58f0b052e3dc47bc85630a6a2d7468f80eb1a752d760738c5e927301ac03b80731ca23c2c7b885ab0b622d747bc856312714f563569494976f2f5c5d480bd176d4e460e2804700594cf67e28f011f4e43d4abc901a9e033cec7d3875f1e011006a1c812fa6ea208c09784009fa3195c1be85b10d5a19043e187bd0ecd3db61aa82fa9bb7376c22184391f71376e7d7844f1fa107a602881e897c71ff450fc6830e2921be437845108ae3ed2437ce670892396a211c05f08451e663569416807700ec197c36f02fa0ddc0bf83e9036500ee3cc803b1efa06040bf886f02d605a4195832f1e822f8c2d8856d0b5615841fa8181030600b40e2820d1e4921be3cc886f1bb615b40c085a30b62060c7b68deb1dd6148c2838a1f143600b26f5c18102fa168c2d8814b27ce05226edc86f1d220e040c0836f02fa060c1f993b9005a09744f989e9016e268a437c79900763df44378f4117c708341098f25008e3942437c86f1ee21a542b685ab0b620b942b2938290df3c2c2b68f7d0b5616c420c86730882261c2b188e526ea21bc49c8e5090df)) (q (ReplayFast.packedGroup 6 0xbe05f802f02be0ddca088569032a00ec03e803382be0ddca088569032a00ec03a866300220794119825b03ce0bbc02b893927b23dc4760832f1dd63a4404d84a9094a00cc7c28f7501161ab439c883d1092241c06045699efa08647924377812e3942197c15f04b64f647b88f7d158e08643398f252842065447689391d22210c018808a84b73df410d8f6882bf0cbc3de825b012e057c0ca8e51007601e403d80730ad23de47c28ec11ee200ec039837700f20e0414b84a914b2316a12dc15f032a00ec04b838106ee05fc12d86870d121a0ca44807e84b7057c0ca803b0022533c32b81e7004207141be85b10ca60bc412d46538cae057c0ca803b0022079c01080971ca207141c0837706fa16c41a0856900ea080414e86ad0c821df43b345699e82083c7b4425b8ece190436c86e8832b013412d415f812e394404b80591e4a08547b4819502be0e041bb947d2a160b920afc3770b5606549cb8f8523c63c2c0de8689038e195c1be85b11f1a1fec3e186770fe23dc42b58f890ece0fb429f87570ca6057a0cac689038e3f443e38aa282bf513c5b386a70c8101667a0957f1e4900be05f8059176e00bc04b89bf1d5500be0af802f0de22edc127825700221d141c0837726b606520afcbb7012e1ef475587b504ae01445ee402f8e8a16ac1bb802f0d5a2f8a017cbb702be195c4378f5f1b6a3fec80f820b041e095c12789231f4e3c0401781e31f8a55e4166844f20364cf43ab8ed882bf2edc04b886f1cda1d141bb85a306fa16c472685691c8e2134721815f1caa3aac19e82090612095c4918f2d0a46141c643415f9c8e390c08c8e6d1c9a01943de8e830cfe0c4c29b815f10da0f9c447913503ed213604b85691c8e39344378e6d0e8a16ac1bb837d0b622f7c75587bd0aca0d1c741867f062614dc6dd884d15da3de473c88011b7a1bcc6db484d812e1ef4741886f1cda00bc0298e5b109a24922b4c0971c9a15a45e58eab17bf014412b4bcb812e21bc736818102fe1ef43af8e831c9619fc5e5830317be396c6f5884d008200440b5852d124b1f0c4928e7e97bf06040be805306aa05225e5c5ab0b6205fc9c5816d00f615822b4c09710de39b43a2836f0b560ddc2d1837d0b62390c2b489231d56392c3de87c305fe39fc292850905b636843fe8da51006368a491c05504ad15a604b8e4310de39b472d884d0ad21f0c755825700221ed472a8e4d03020ddc1be817f067e3a0c0b9830b0cfe14b44914569909a025c4378e6d1c8600fc1f58e4d037e1d1432b8e7f0ca215a446b88dd283a2f743de8e830cfe1d5c5e5881f05b61a9c6ae8e4a97bb025c1b7837d1d560bec12794de909b025c4378e6d086a2704730405980b202fa3b9d41d0eed01664df805888031cec7654059812e01642008bdd1ce9100672a8bdf1ce1016604b8bab10de073412b824f00a20134008802f00aa255c2008747294e01647968e3f1c8639e47388e6d0c92235422694c111ae14b4a028d8326fe398202ccb3100b21dcc7f98ea71f7a3be422781050116210c470938d08ce1baa3b9c0591f72086c7778e951f223e6c46a81050ee510065d5801112ae00bc426840090df025c1b7837d137e3bf43318257049e01440f182fb0f822eac426886e975734147388e4d04223952437c5b52b16168c77e825700aa013424b802f0022014412781cd137e025c4ab8f19080321bc5d584011f2e086c7f24bab9f4e086c80344019662129c2004b319daa086c7624401a8a616d42d1849702fa01645d58ea71f7a3be404d846d07d6112c59884011a0d2eaea2985b50b46125c0be821b17563a52437d453005e399c7968e3f1c7639e423684a71ce21cac43794789e33093c3a286ea9dfb26fc04b8eab1dfa39545ef8bb71ce13bf604b89bf1d563bf45db8e749dfb025c4df8eab176e2f72755ceab1c9639341048e549b6b3d7c1058f3a9a1336d46848e709db320ac5e54ecb8d1e0a24a4b4d5d849e1b9a682cd051ab93aae7558215041e3c82755cf4904163ca273acf9f04323ca25eec21b17b936d66da8f5704163cd26dac21304323c826aecf9f04263d22684ce4d041a392a682c21b041e3d5a5efc2170436392a5eece71042a3cd212dc66304b60792578c0e91d952bb60c0818315da2bc40164bb78e8a195cac24ba99f3e3cd41048f5695432a8410b82111e412a86794820d1e9127063a286572961213e345871884af093ca74412f8a6a141c66740ef8cce4c6a05fc0ef002204bc7e0884f13823d6c05f8ed900ee01ac12b40bf93823d6c427812f1f8203bc00880bf1e3201b403d82579cea3f64222844320063fdca3d825712b2196c1b7837d03ce25fe3e382fa817f25fc4e0815301de037c040807f025e3f0405f8fe91f025654343874923052706427812f1f8203bc05f8fe900fa01bc7ec8e75088a400c32d868929763e02427c84f12ff025c73a484f825e3f0407780bf1fd216ac1bb837d0b6225fc80191cb0cb6213c7558f81020a52ec76c86890d0e1a140398f5b1fb202641a3856b1e3214fc1898db292ff04bc7e080ef002202fc7f4817d0b4616c40bf821904363cdc7d18f810cd2079c98d83e727960bbc0db860d0a49213e0978fc1017e3fa42d583770cb63e043a494bb17b61a0c342880117ba200c5ef412f9f0204bc07780bf1fd216ac2d8884f1cea) (q (ReplayFast.packedGroup 6 0x56a640395a89ebf175c7af55a9ab520b041aa94f71456289c672892b037156a640395a8ab5755148d493b300f2159aad4c1b91f7a0e44acf95a787b2232444f8c61191633940f680dd198e1bc4ad2c0eb04f9568e04b8c611916339465681ed040e022483e559b858253dc43c87e12b35568602282f6ab3f0d3c645559d811232b208ec2c3023a0bdaaaad5551b811b5644d88828da7523c7da46138daa184c369559b858221e41e587e303f5566625b8be29e030e9478082f6a01f1c4c388900eab2b1bc4a255593815a02ec0cb85d91c215646370826092570374383892aab1f12fc70d558b81d24d22ac1c4cf2ac55606074893eaaff523c5514f79856a3de2abcd48f1ee955de0e682f890030f4c38982990d262002103c3d50bf654341038800aae7132c088556786ea0992ab0c6e104bd557e1c78aa2aaab07b46c8413987663dd209ac7810fa5001609c8005026954e60e59016aa5b0a9411383d30e1e29647ec869326a954ae1a78af2aa2f166ca8b552786e60bdaa85c7e304560e1aa7bc3a503b61e0417c430f82ee4cb444f830f08413ed62f78fb4a9eb35cc7858d169fd303447f454e999ea039c67e54cd84fa0c241ec54c783b61e0417e5349a692220a44ec111106a227270bd4932422385aa5acd531e1633f2a3cd4791aad52ce262841b095952c6997819ea8b722cc44f81ed069e516aa56c3bd034106060c082c3266d529e18f820f063144d613a898d86ca0c7a33dc0f722690afe4c68f48857b0504aaf40a7814e126a0f9d1572a82489a04fc0eb076e08841cd87d702ea173405b893f1e1621c443b889f0842216444d827504f60af415f810d047a08dc33d81f30df612843638035013e547aa49c0e7077a3cdaa45d5552913226c43b547b91064cb444288a511920d7aa3ccf0b1a01516ea7f836504e9514647a88d0a86f498c1069226a84749943f29268a8430e9436f81db04c94fe603c93bca7cb3f9443f53d981fa123a9b8d3710da14ee61108ffb1e154ec609d814100594e462cd8196a71b1adc24a537fa61e0bda9a1c3a7286d3d262e486cb1e914cf652c87a10e1e512c1e982271fb124de0a281ba840f081c49b8075091d4ce631293b0a63702b45db4fcd86f60db41c08fcca30733640ac8c2ea2930dec1b682f8a26b03d401650f59022338280fcd6901d2346280dc2c50ecd3b6676c8e7096d70be417d805103c92da65b48b6b0c8135963618d648abf0b143be855e822f1e8c08b5017858600b2809c7810f95403e1d29337269a0b14320500783da4532801d211077a54e27fdd52b10e10c3e13a830f03353fde2e289850fd93fce99681a09fd317640cb4fe590b63c2a7abc70f0ea51ebe3d78f569fb30a647e0829c9fa31184231823081e3168c2da80f109353f369a69493070d3f1602694ce9f7b0ec47de4fc180ea4f4a7dec3af1af93ee616283869f6b039c0d04faf82b2066a7d3cf0105fd3e8e1c3934d04561902006c00d026d3db61d28f6c9f3f34f46c280e91a4134f607380eb1a793e6e4a294051b053e5e99783d89f230e9417194c69f1b008c0b74f898ec219027c2c06b091d3e0603793b29efb0d9413b4f7982a60c627bac0e90bda06827b8d29b109e03727b6c25f1ed30b8c1c348018bf60f544004f5f828a065a7adc7130c813d5e3d686409e9302ec7a0c4bf2a453bae3658eea9e7708ac1454f378bd2068279ac3a901a2098a796c22b0d693ca602694ac9e4b0564790c5e9033d3c661d2814501a2065a785c5cd2ab907ee3208eef03f60cfa780c37b04c93bf63b594a49df30984132822705613bbe3cf87a90c813bae05d823c918f231c44e4ecb82560ad417d4ec184f6227c4644ea78e121c343204ea5877253da751c3bd27f1137e21984de920f11644834997889e265a74ac3992ae538ee22693e497bb1e0c71d493d8bba2f72476c66f11d920ee02f883a908b12ecab344e1887e1382412c073127900fe01f94cc82f305e4422411b82f2046a3acc7db0eb105ee0bc8824813f05ec04f422583820892748c3991c8d2ede1ce8bb6814301d40504e8380e21c0273fc6672af139e634391829ceb113ca454e71807e43d272ac39b2a4d21061fa945080cf019c4204e4d80aa4ce2079c3c927e203cc3fe4e4baa5a08da723c5cb2aed21ce2e588732aed390e0a181969c770b040a28f6c9bd71e7c3d495749b7717cc1e787fc9b6f1744272860e9b6b0e341ec4da58bb255826d1c5c72ab92a8e2e58aa29b431e0c2924d5d8b42065a683c70f01b934167528ea30b6d15162a2819e97c70684a6d811297bf0394041811297bb15bc9a14bcb874a53d417c4bb78b9a062a5b3c3c919252bb626a8110958f17f40dc4aa38172062a52cc3d30e1e4d7a4dfc5ed0ffa1fe41d686f129f6068249cc7a1296524ae1ea85fb01ba1ff438594b2891f0f548a4435f875e08841ec8367060b0c1413a431d8906123c2db431b863a0d7c18d46ff8d521bfa492c5ed2736067248cc5e509e624642a149078c925214a4548ed8c8a24aa447d03322ba084c8a6486fa28a4534105903290db0efc13d432f8302060c197484d8d1a1c52424c011274120f63d188b08dd3195c343957c8db301d4a1446538042508a2b4c5690872112c7e645699f5e10fc7da4377972204c45c4432f838a0134016425b8c92501a0afc4872311) (ReplayFast.packedGroup 6 0x574405d81e91a7217640cb82e9070e3f446d2849c83d3128429c83a70356318405980ad10da0f24ae882211f3e03fc7af95b913060ef411080ad0ed2338caf08cd1198e0e6c2ec85c50bda484480187ed032e220c378823503d222949f8914704ea169c1079599093557967e8838690db14e44368c60abc7457c11a914490db06acaf1410d99c631246178cc7073608841de95b92422215444b8883021a08dc452886c894314e463081ab2bc61e0c059853918c206ac1e4829f1f3e338c6248c2f19a2336466387d7044205dcadc8e170b8a13cc2f4900310aa221c2cc84a10221578e0598c4919ca30bc11080e7198e1bf480155e199c6312465d82211315577ea6d810cabbb0fa4aedc3c7036908f6a44823cabb307ac19f55d78cc64d62aeac221046d574e2c193328aa71ecc2a985f9035155263d283408a7314e40dd50f9877e03acaa4486d841609d2353c5d5092914e60da886d0bf631849f886f1182602cc6248ce3016e0e641108f0b10e221dc44f889b046e14e4353820b04f121b64368c1293170e6c72a898b1dd521b663095d121f2338c1108f0b10e2227c6638ce50dfa21b20b3c5f902ce06a2ae8c0b3189157263ec95c8ab9f0edc1df8dc2ab9b1bdc80155b9877a4cb444f81a104f6176cadc4d139a2e200c68955cb9ae6200c6b755c9860a3ed2abcd489046d0c1643f888310be229418254b5842e48c26a3c87b1a8d41f61e483e8a0c702dc35346d38da63c2a6a5c3bd077e352a7f9d53104e934566b880b71a29364683e9063042e421a6c2c7810c8224e4385935e9a4336446be8d21296a36141dc95789b7316bc2d085229a5f3704a3c8d2f1b7221c41de85ed1fe5571e6c88cfd1aa652d405b95c590ee226c11d454b88e6152aae0c871077e4cb47da55bf90ee02dc110889b046d56f62fd9344ab4312fca84c0eb022153ce34987caa84b13cc2a2c5e90a894e769908114a2b345648f39509213545668ac8213043247329bec3b917c54cf64a78948a4cf01ac0378296a2bb53cc1f45159a0ca083483d50f98a723182819c3c51f230a8c1f44f858c6618e438a4f818d1e1c5a3acc2012a1a3e04344909f24ce086c94a40b381661d641e288689e330e745514f01873a24ea3acc7592b813b868a7830d226d34f635087d08eb302cc1ee80b3078634f40f58ee1040255047c0868907860f1c7cf87589a7b02cc1e18c8b1dc202cc1e38f011e32318469e914c844b13ec3ce877d2035003e112800e9e3307b46304f0181660f1c07f4ee187be02ca765c5a9035102ce99e80b3193938fe21b90c681670d640594b3185820cf2059c0b305462cc2059d33d016632726c7c06d1f0902ce1ac80b29abb07b483d4d47931e1fb25efd0a10fca4272059d33d193a02cc598c3a507d1256e29f8cd891eb40cc87c810b22b1228e7298f6b04363dfa3d4d033204a041c84b4759a06607cc10d915c8677216c5db42f5929e1b42059d33d01660f9c64e411d874a3e4412682ef1ab903162eb8f188167338cae082a90166071c3d482c10eb203141a08693277a008403a806f0f4a04720d3d02f206a085c81d411d823a0b041d282f50f6a542c01781a71a8e1f940738ee0823b0b041d2811d2a160bd616095be823b069c6a380e7166238fa062c7a905821d64059807906764f3c9de81b52b7a05f431981c7074a1f2c07f82f5023a0314a1288a285eb05f41d2824d04860bd49ce48a3805a20b61c385b301551d660598759253603740058515091d1ea605995c105525434aa2935f1c6514e60758cc68167570467180b3105a0b0419f833d055256ec3cf87ab0f520b04a7b83a5036a05f4a85865316d205ac29c802b1ddd20b60598759053e05b46458c61053e07b461780e7105a03fc89b482d82b233623acd5c1055238ca35fc53309651a9e5db93210219069e0d38d8e816757041548ce302fe02cc160833f074a542cadd94f70f521e7c5b48539063e3bba29cc80316e50c7e4018b74816702cc63041a79006364a0abc7e5216502ce64595c1034e0aa467081ab1826338c7658e33073a28a45138a25145607b41db817f074a4a6c06e87a3091e1e243788cd901be09f445088a3114e229444f885b116e20d447a895b176e24ec05980af0256531c49c86a72a16331c15a84cb0bca0c7c18b811317be12cc0ab821b083a14e441687350d7e1f943ac86229d9706ac60982a919c6054c0d28e3303da0e9494d80dd0de2331c075914f0f120e740f683b704fa40c445088a30436216c45b915312760c7c3da8eca83b3525c4cd41a7ab820aa4ae295a100da50040d3937d03960b144b7801903b23c04a6380f31c6557161548e3302fe0e943ef85fb2536123c9a6806b011a1c044b7801903b23c0417e865f0eb603caad0c3a500da568404655c38e7e0372ae0d33d193956860ec95a0ab7f53dc77755bd874a07640a082f6ab770b043d2833eab731bc49cb40c581960312adbc06d02dd200640092051f82123aadac07912ad56cea86954526bd56c6036806b035103161d2818f018a405c17b4e1d81d238728add117213204148ad533d87ae4cf2807c3d3201d56be3d2929aa67b4cf49f7421d98c233846458cad03da022434e821cab47568c0dc533da67a338aad4c3d1266d4cf640395a9054a4cf467255a9ab52338aad2c6fd2b4956b63d581670681))))) (q (q (q (ReplayFast.packedGroup 6 0x154e2f783c1033d12361e09596857f0d641f441df8baa12742d6852882f305e470d84db1bc505e626582be82c7574402382f682831cb473b40a98152338a059c17f07960cac059413b8b4a06a2059c2871d964eaa054c1410aa605e4ad78b73091a4dcc05482c106aa058c0bf83cb0166504c0dd95ad16d6077c17d813b031e20b20a0c553015205e43b681408f1f05fc3ef896901b91db615395af1c651dae74087e51ced154e0dc80a9028205e40da817d06a60e7c1e582c10aa61f7c9d595ba8aa70a9c719445f8d96383a0bcc17919c508b611680c7132505e60548179037202cc0a082b31a0e54d40bccce3028205e40d580a9054e02cc22f8c4919c2322c60986c3016e3c2c43888771c6622cc44d929b01ba24bc11d8789051e0d841b2848f02a6085418c445f828205e40d580a9054e02cc6708c49198e304c265855282f3338c0da80a902820a9c1e283e7073e4f9c4348ce1191638cc3ef829f01663124361839b0fae28945148c2f198e3364041808502ee0ee4ad393630bda056405680b1017621fc44088871ebe32ec44c8985116e33442ec85c509e6065c3f6859902561da43b6876b08be34e415a94a702f21e3ca8f48698152050415388688aa702dc9ce8f0a88b734646ab8d6f273e154c6b44141ab3a338c22d8141015206e41e8898b1a0e4a6c14f88b10f7a1efc04b84ed212a426c84c909708821ccc6fc498b88b654d2434cc2f1916331c670875b8bda154e07484cb26f9122e0748cc688b70d640a041fd88b612720a0c0a90166579c0be83a72b4607f416083cb2826122c5b68b71037256b40a0448babce568c0fe80a907960b041d3817d0166154c0dc81410ed2122c3ef85fb070e087c3ad8ab3131643d23adc1b9058205043ad886882831d6c160816307960e9c0be82fb028204ec0c7882d0c562daa416c02d0cf608b4416448b8eb6122c1608869874e0f2c0be94132b591d6e1e581c72ada06945984553abce568c0fe80a9016606e41608163161e2c4c1d383cb02fa504cad682fb05f2050409d867b005a08b42a9416382c654822a9c3cb070e0a5ca6781f9011a228a0fec1fd2b464fba15fc4c51bf107f667195a3015206e4683875b2b4621a4af381fd057e02a40dc82c52bea02a438682c3058a072c75386a303be19ec2a941df8282077c17e42bf83fa1d6c1bd886901520a645ba8fd883fb02a43ad95a3058a1e04ab5875b0ed202a41bd95a3037221a4af380b3053a0afc24580a9016607f43178fd8857f0b0c0e58d5b1626373433d82bd1b960afc72a4b758d4253ca3adcce32b461d6c0dc8d0701511d6ead195e701522dd43ad95f30c7a57d6315956aabe702ccad195e7037221a45ba83a705f61d6c054813b02820be40e2867b0e1a2dac31486a30aa7404c2a987d28eb70e9c17c82fb028202cc3ad94cf0e992dd6ad180a90f021df45ba956b96e612347534b73961e201c5b94b75abce568c0dc80a9074e21a40be9413016607f4246cb130917201c5ba41fdabe61df43c083a70c821a843a687530dda123424582bd032e04ec33d956b053607f40164869ab4621a405455f38392071c14c55f1a65a4d8c66355efa4ca477411a910eabdb0e9c7af81451b0957aea8883148db30a7436c8298aba30bdcae881e4abd3198c37355e7ab4606eaaf0c78d0fed56b616087810efa07eaa09c7e32825569e07484cb26924d8a70ec62f0dcd352670e8d48ab4702a4abbc39f270d4d8e1dc8f749f731f847dc5115a22a0a7299ac32901a6006c116956b222b0a5c34793d29a0717549b148f5900e340a3d4c7010086006c06945398f5223d40828109222902a605483550a713ef66c7808e857b17641d382bc8a73338c05493350a7255dc3f783492b460e447de95a6ab4706ac64e559f812e3572abbcce30a724cd40d59535993a521e4038ce49ae735cc4038d5aa66b02a41ac81b8a5fb0f34ad650f582fa4d142ec8b389c2f1e0c9a1486d8f06175c4364d85aba24bf417b47ad8ed255da054cce3266a02a487a4193902235ba086c3cf2a6902a608693351c2e1fbc05985391b0a02a4acf95a281530374385870702fa0e9c3ef83d5269a4a6c2fd82c10f621eb41c3948704623d7c0118027015213fc32085b70326574617b866705f556664038ce2a66b043464e4e1799ca385c6714ff7877e03ac37e85eb097e11749954e17821a201c64e4da595223ed26c2c10d037107a611095cc821b3184ae8810d0a7206ac1108c2f19c2039c0f44d3985f20e1c0e6821f047121b60a295d283d35734663410d8a7206ac6178539074e21b483e95d103d202cc086873b0eb64fc415a85f702ee338c63087d7073608841de8e17152322141b3410d82ee14e41d381ab10da0f247cf95d103d202cc6718c61198e04343eb839b04420ef49089003015a02ec43f86f11976217c9f885d9056a169c17c930f09391d6e17c866316d512862f5933485d326643fb41e98a720e9c0d5817d0ed231840f482e90fbe0f2483e934d0e763e7c9f8935f0bb61d6cae8822109423524548898b1a721b5c6c244a1844205f41d387df269a197c3b480b3077a068444188a504ea28acaf086d703da1ebc64542e98a7206ac63081e90d6e57446a5876919c63394617839b1f6a1e0c43f8ff719a107a60598539074e06ac0be84a1015a3d7c43687df0792) (ReplayFast.packedGroup 6 0x77e88381de9b631eac0b54d138786344a6d6c7890f9136ae3ce87a72a3936a634894089b3f0ee41e08dc29b371b8479a4d978dfa34326bec3970fd935c6318946e85a3226442f82d1047135be43f888310be229415a95d904e935963ae878688bf117c7088d710d8a38c222fc45f0d82359222fc45f1add35deabf8f749ae70d2c7cb4d69a6425682170c34b05c11dfe2ea84ed09351ae605686b88eb31dfc3ac4d5b8cc61b926abd48f29253556012801f01f1354e011801d01f9218e3d188628b2309ec99588a10b22217a6a5c3b729dd03ce2fd929b0ec603ca137c395155a4d8413744fd8eca13f41654d2f85920cfa16fc2b705bd348631e802b05953466011801501a9345e01180d49a2b179caf048cd8f1223325b9cb7316d9344e1ab83e89a1b117425f84b09a0303f40d448638b06519a096d53d10c5046e096811a99ff1a1c3204cfd802203f20b3c3cd02cd33e6a9494891c8d064e3b1819291eb0a3c157441f8ed21f2a118c2212b71003e6718c13001e23d443b8859198e312405b959d083e32b2007c231001e0f0c1d08f9099eb07e414b4adb84be222602684f78cba079a13fc2c90ef613da13ec27f220908c611881b519c6003cad78dd519c109e613e836104f108c66718889055208c46094ab18d6e126249dc215229522266718c13111208c61ce823111ea31847658c48919b1da43e64889801e0f0c9bd400f801e06ea3acc4090cd50b863ac888884df04c417041f38efe1dec559400f801e02a41d083e504de003c1f283a1015207cc67f8d0119f20d340e791dd262a54dca1141f39916003c1b4836d03e60e841f288cd07120d3415b88f510ea22b462481cf043a1f9416f48cd8152355405b8e0f221e511c99a91dd0022010c88a90910432082c93192270d123f023acc8cd07b107ce0f981ba86cf1dfc3e941f3801e02a41d083e503e609be6d58dc1069a24ea0f9c00f07420f94054826f19fe33f46808cf9076e07b41a6822103e6489c7b38367040e53a2137c00f0742383c0ba83e5071206d46bb826f1afa355c765947884df31841db81ed03e6489c3ac820704de0d9a556c3950b8e04c40c4493b9b5635c468a81cf221e511c8ee48f59e163122457c3b91e49224e0748d9e8d73087c131461b8f421a92007c00f0375107e2628114801f003c1e283e9015e02a40da8e330f1e037494d828f0ec6123c09182ca843b02dcae28f0a801f003c0dd409f80aa52fa007cce3015208740078d971aae35f4a3c8d01072e3b2a007c21d001e1ae41ef82ad1c1e027cad9861b01ba318439d81ed247e1f94920409f9c1e027c63082ad083e07b41db8f471c351b4e43a88ad05b91ae61f483ad07920f1c6f186d324d23d9c3f286b903da0d9c0f9922704de1d6235ccd53039e571a10ec21d1915116e0448be2843b383c11882b72bba0aa40da8e3325361e2463083b729fe22e4449821c863305642f483192a22067a20fcb75040108c60548c7683270054165400f8462345c3b480a9001e365c6ab8dc128f234041cb81cf016e21dc43a8d47113622b43618e4b1b7e36c4057c2a7270d003e0548d17262a08c43b4800f036e36c40578dab1ae2374c15b81cf07260ebc1ec934705bd02be0548db10ed202bc0c9841f11ea0e5c15b8d211ae5064e8ee81cf1ae6356c6838192815f02a46cd8d0715b5003e3b483c507d20a9c56d82b7069a003c6b88d151c62073c1c982df115e216444d823b0e62558c6fd400f8ed20f141f482a715b60d3415b826901520e5c689841f001e33e467a8d0d039e0ee47ba82df115a2202007c397069a0adc69085cd02ea0e5c3eb82b715622ab468c8d6f1ad2116c1dc8f752b4e020c042887f015e216c4c2885f12761fb409686b9001d344e56d8397069a0adc68995cb1a43073c6a58f0a95b702a46d58cff1b52355405b86c31a8d08c60dd8d172bba0f7c70782312b66186c06e86f1191602a404f8e550fae0e5c63083b703da3d1c6d694f8813f02a46d58adb15be027c67f461b81fe34847cf914f03da34ba118cd172bba0f7c70780a9036a35dc1188e55072e186c6ab8d7d28f23404765c1cf2b7d39566b88d152aaa073c8859447239d186e63095cf03da39547a38cf904420d9a118c2012766186c317801b046139560ba95cf1c370d9c6d6c221189135de0548dab15b62b7c67f8d97013f027c6bb4367872e1f5c15b886306ce53e445b932729fe1fc4a7a4d4baa7a21d2369c0a91b5633fc6bb8d2b1aaa36b46a586d29c1f02a4702409f9aaa027c6cf4e0599160d3463b4de381520d3467f8d771a5635546d681750732039c11095c89a2f378c0dd441f87a21e3c2fd80dd083e048c14781a891eb23d468b4d9b9b5a201c6cd4db19c0a365c1a88db09c0b0d341a78d9a9bc740ccaed83e9055206d46f1821f1c6656cc06e86f119c6322c3eb80a918c20edc0f68c77072e0d347a394f89bc705fc0548e330fbe0e1c20f8123004600749ec461b82fe55049d98079035200742d4861a9b9b005400e808c9b971dfc3204d478b9a0e746a38bb69b0b098c12f8d39809a53623bcc5a7092d1dd6026804b05ed18563bc86150ee92c4e88f90a9020a458a559c7111eb528966458cc72b4e30ba4c5c011029525a68b9912b020a4352497c2fb00a20be2434c18f1b0920b6702958f1c1d1db6013801901a5)) (q (ReplayFast.packedGroup 6 0xa8c38c53878baa14842d684ed0d4d4dee274860ea1cf438c3f290e6a6e7245c30144038ba2100c30753618cee4f5a9a3c5d3032d4cce2e7858126654cd6780948f033d4c9e1e9935ea517073c00152638d0e10a2928c0ed29f5490607695cca47b16140da5217872a06227b3c075279d069e0d38f66a3ef0d54add4faf87723eba5eec3a717b9475e1c0802f0d6e0dbc131435f914e0d7a462c3b729f10eee1dd88c4a39f42ec22490e0a36f0be428f82f6a36b0da41a05183a12e082c91651778a321a9a8b9c51705f5459e03c943aa2cb039ca56516380f64e0a8a3c01b0022034a89fc6950c8144ae0058560a2430864105924e9f373e6c476511f8f02076c335510ba03e40d685d903521c144161b9836905f10486090814aa09b07148265101a2b20bac7bf8e5321f7084c7a243298eea0ca287ac5bf0b822eba09fc015058604fcae84f5f874e3d7a094c4f9025142b622892caa0e3170449f5067a032093424c501fa03e4b5421c92eca09b072412f5035886e432280fc44508a24b1280bd261213208548f24fe98cc61bb27e0c6b7005d3ed632c865d05f13e9e32d93ca9f4733542b78cdc9a9301546a44873873221ca7cfd1e5245e082c84c4f8d874e54e417d82f9038a4ec27b4c413002e1902094c2c302513d1e09f85289a1716fc2e085bd1a151e162cf85ad0f0a196c29040138026004407c4f25874a3e8a688c5bf0b8216ec6884ecba5c24bfc22290d49cab19842074e3380e2127a702c87d033d0bae1758f689b971f7c160945c9b23372c7198e05041a08646c84e339b96086c1088d909c0b419c10991ce9b97372c7028209042a3642702d23d041642b26e5d1f723ae083c8384d539aa6372c10682192109372e837821323a9354e90b90e1041649426a4c3a5009e014c7d34cf999c2489c918821b20f53386670909b04224242670c213041e498a039c07300ea2cc2512c3a702fa256e9a69017070d244e88b823523c9224e1db94fe905b16fc2de85bb1c19194e0448d5c8a83244c2a0451b8bba1502245c01b1f19117e556948f115d05e61de817702f110063bd8dca85c302f436295c51d210a0605e86c519f109ae0f691ac849305fc76581a8840b088413b419ba61e54dca23849882f34cb44598421033609ac18a41559f2e3dd2079ce55001f02a471983c9001e0e8c6a9817d0fbe05e40aa8281053e05b47c482e119c203cc89c8f9f044e11f414b820520a6041451240f3801e0e8c0bc8155050238cc1e4829f05c2354c0be87df01fe4f24113838701e6097412f80d104910b866a98f8902da003c6248c77039e468c73f9537288e441c8db91b522021f94ac9428187ce05560bc8e330792003c1d18d5302fa0fa46708155053e38140b68f8922763e7c44982a3203e073c8d2953729be511c0f0804705c105563ef80ff02aa0a049e4928b26bd0c861c38321052d05e61ab8178858f0ccc9d54179801e0e8c71983c907d2100415187b10fbe05f46a987a5021a512ca26827d0b4e1c44389815505120e1c1a18d2f058e05ac008806d0ca60784670865f0a36122c0d38f4709da05e422f91748917122c617465f8cae197c3e5451b9c6604342d387a5289a354c28d8f4709da05e422f92b48a373d9c80f851b0d86352228dd23f257a08348fc4401801e354c1d18e330f620f241f482ad1f3e03fc3d2810d289651342d38f2508020d0c19f812302d60044036882d284e1ab4a4a81970fa2146c3e5482d801e256c41684eb20723e46107915092b703447f4877f029d1006156895717721004347801100f21c6431386b303ce0994068882d09d645dc89f895b22dd3c96719810d0b4e1e94a26944b001e0e8c1e483e9055a354c7cf80ff0f623c940688fe921f63e441a193e9206a042c27691629f23255c200801d0efe4efc24e4f89a306322a695c65726b1224e4498d2a9277355449d86409d970cd41c34e559aa606e26c7c7290e4a45f26a9c00f03564fba690c3d52b5e33f614f816e9003354c72a4335866a3b2a170c2e110021cb4857810522cd2006856810522c90b86891872d224108761d782e083b31dbc098904c801f003c0dd4193802633f2079c0f32696198c0f3812f8026004407d40f3809a50a40f3801d0c520b2a007c00f1c660f2410e83a107d202a43ef8357053e06d49f3929b01ba4d343d087bf0f7203cc0c9884f044e20041c382971a42395476580f71272047c6e693830cd2149cace84ed02f2411486a90c720b204bc85c41938c4e542c0c981e681e7003c10e83a11c660f241f481b525361ef43d087df27ce4d3414f835701520764113825f04ba20041c382971a42395407980150dc650ca0ecce3301ba0e841e495b322b2363c6e695b703b2123a7bed3451f1216da49dc653004e03e20d3c1a7043624ea7b3d14722ca08640d34f5b839600a400f816b068d3d1e32d84ed0929003e00781ba9e4b3e7c275882d22c5003e1f3800e86330ee41a682b706313b2e0918e558ec60b2a725c2b71b2f0ee418c421d815231dc6708ce3182608746244d158bd603ac6cb499587761e3468a899529fd391e7be94fe9c8753f413c4e3187523fa210ec1cf0d86087270dc5d70752032c7214e11841a435a707c3bb1a29378e38091589bab039c5f14dd3877e3ed26e1d3991a1937062fc94669b7f4c54a9b94471c9a) (q (ReplayFast.packedGroup 6 0x202c08f8045069e07443d28c8e823f202c41e811f03a30d441a78daf1ace371208fcbfb0112189c8558d6b26a21e8c08f4045808a07449508439215507465dd8be4808b4aa494e844f214d010e6f6800f0cb61a8c32e87bb0466011419182b31bda00d432d86570cba190c3de87b50f76010c947927524ca0b1c21a8209213a49f491993bf2429010e0e881cf0d8a08d40219557042a424c850840710561852021c043080e105446e9291283a1852021d25d22220824021902c882b10d420388dd283a18549408e8322390c8e6d382b323be10d422791e129564192022c233001e196c351865d0f6a1eec02284150646369e15991e4882b0acc8ef43238a0a38ac8f640458f761ed43de86a30cae196c00780351bda0c8c10482150cba369c17e8233008a0acc80b8415245d01167158e25008a3d9c816c0d724513d9e21a85051e624a02712d0930a0a4282191c3231c4a38ae11982b29c4b49a4282925c864708cc1914da78f761ed43de865d0cb6389411980351bda003c32b8e2b101636bc3d18da70ae20c8e95c92610e620c8c9584e2b869e36643d2880b1b5d38961a88e249bdb37b46584e25839e47ec8f8850523e937b601a800f1022324a6b3c2c129ed2f665ec9201042a42fa01ac6a3001e00d46b38c9f069e32343d2880719d1359e6b386a3195d359e3da87bd0cb6359c3dd87b50f7a195c32d803517e61a143f292a3086a113c9558e2f215d359e95287bb0f6a1ef432b803517e610d422787b50f7a1a149568e2f2165357e95287e525452fce95d92b8806b1a8c673400f8d4600d4673800f006a2e92007c7bb0d0a1ef4313865d0d46195c01a8cb10112003c6b38d5f012e2fcc837901727e61e941049085051255126b3c6850f7a189c32e86a30cb6195c01a8cb10112003c6b3809726a235ac6f68ceb0de6332a6f6d0c120ea10d410490cf28d2422a6b5d0af0e4a42c26b3d3f30f46025c08f41898412420a08fc7191162047c5f2820903120a245fcd093086a42525f2d0a5086a429a0c4d081086a41fa007c7bb0f7a19743518657006a32c426d800f17ca1e8c6b38bf9031213b40019301250a0824392924d12124c0a0c4c4ed0311359e3d186a3001e02243dd87bd006a2fe46afc09721552fe62b98cdc97cb2f9401a8cea97ef04ac2934bf3a0de438c80b82090e4a421487282890e2d2f963518809001d062600190d5042a4ac208fd069086a41aa01ac7bb0f6a1ef432e86a30cae196c01a811f0312025c90d8bd9195e141421a844f21a21ea4859820928d242325ecc7e52186480c10a92a48313047c01a865b0cae1a8c32e87bd0f6a1eec04b921b0312334a5ddc44f08864a7410a91fc8d4f1a9c3d4820902ad1ea63f290768d4f1f94861908d086a025486841898a4e04ac3538caf1746336c2b98bf9036206bc60a8c310b9a0e740c48871265a22bc64687a519d20f047ba8cc88d4f1e8c27a85210b9e2fe44028ce883b316b42cf8520823f025c3dd87b50f7a197435186570cb600d45ec811f05461a148ae93bd1ece007400883a122ba551419982f9078607645fc86a7036a1ea4068955a8f5313bc5f946a7a2ba002c0d484ed0b36169c5f2849517b507660d881490a4e076463c411f8f761ed43de865d0d46195c5ec86290d0a0ab45dd839f05fa0be408f82c10d4e06c404b915d00160a249e9857727e600443d9814b0be254023c2c5cf26761482353cbbb0f6a1ef432e82fd0d461eec32b865b006a2fe43d48785012e13b43538bf397b62f9600192b5042a43623d4cd5f0f4613b43d48ded17e638942b984d926011ea62768be517ee2f6c2b784992756439c0c787a89abf359c6af4be5a6024c3428292ce97b735ac5ed84cd17c935ae26c84d31bb9359e4028e010aea4ec26afc8051c552eee3dd87b50cba1a8c32b803524462eec6af8bf91ad6073c27691f89abf06c404b81d9829a2e8c6578c1519a602240ec4bbb8cb6195c351865d0f7a1ed43dd85271776173c0d88521012e238c2d6902d093a47625ddc7bb0cb61ed435186570cba025c5fc938709de2eea5fcc00f17f12eee5dd81cf23f12eee6b38d5f1776134c04490d8a4471a8c01a8c7897b3025c5ec4d6b9abe35ac2ba876f262547e6a0a9218a20b0e7c88283e8a3b332f462580bd182945768ae9073215e0824844515da2ba085410791d8a2bb47e4105923e97b32f7c93282c7842a47a201ac65b0cae19743de87b5058e2f6401a809727ad2f6632b86a30cba189c3de87b50d0a2f6287bc5d50a412f66361809717b245745c6808921ed41b63f28725216641b483b515d8d8630fa87bcbdf0fca1c948599077055a41b687b8209051242325ecd15d20da203c4018bd9273a32ca5ecc00f17b141b604b906d101e003c5d0506d85464e7438c88030fca1c945d3808921ed2f5e26b84dd17ad00d601a92012446203c227803720d900d610a803525464afc227880f20d94f5e87990bf20e642bc4078041041242248368435219a4f3e04a93bf8f5615da836c50520d90b1e32b865d0f7a1ed43dd82c7012e486e95d921b042a439a90dc7e524354aee3f292ba858f195c32e87bd0f6a1a143dd802f1ff2486495c93ab0412439c929928f00de4f4ca4d83e5058d4ec69d5809721cd4eae90c939f842a4ae24c5c01d131545761d0915ca73b0e841e493f307d2) (ReplayFast.packedGroup 6 0x2fcc7398fd7261e027c8c49019088610fc0628daf1fce00c428b851925be0bea02dc00d012e20bc8c4805b0d36230473184410c1a39ba460c44508b218347e9482f9b8a398c21b8e5e8d37003404b805b06e20dfc4178e63088210dc737869b1cbd20be006809700b60dc41bf8451088a11647d98fd30d374c3c04f90190062031428b851903760f9c17d405ba81e39ac2228fce80af1dcc8c440318afe4c3a006c00d1c66016a006c05702b6071434d8fbf0cd2027c8c490d11eb21e544918773200a0034325803120151e560ad8f7e8ee716cc2d08923008a126a006c69b02b6015c7df81c50cd243447ac90192312027c00680310ee6402a018c2f100611dce2d78769085a0bbc018c20f1f41003634d815b00ae3efc334892d1d5200c46af868d2012057c80286a9038a43447ac81bf0b520fd42d087e30b660e146d4900d20321404336809f059a1e5428b8efb20161d5c3bb896312da207c417800c8d37015c22b869b0d3a086c10986f928d23d3237cc3f50fc616cc1c285a90b42071402a930f0cd2027c6af9189203208cc8688da9059a1a3423385011c5e3d2c7b28f6101de52e47b189510eae1dca368c6a90e461b42310cfc31c4a3dba02dc15b1ce61a6c02b8e5f1abe1a3473e90190a024624233809f059a4c3c119815b1ce61be430f862100b639ac229872b1cde145c740877712ce253c368807080b71be431080571cbe071433490d11c9e4064280809f059a056c739805b12a2507410887771cae0bc474046f9838a015c72f866921a2393c0df8d5f0d1a39f42d483f50b421f8c2d983851b523a14336805502b639cc37c8e6b02be016c73b894f0d5223043ab8e8101de1e2e1088e568df306fc80c85011abe19b404f82cd08a639bc28b8e810eae1ddc4b1881f0d5201c673b89231ca5016e6af868d1cfa4624233930f046619a40ad8e7307060dc40af892d04c639dc71594b880af0fd43f183830b661f841c285a906f216843ef837f038a0fac02d864908a237b48688da90c8219b4346906900ae01ec03b8071084e39241a382a11c82393c7428e7d062609cc0df8d7b1af235fc0fb86f90f164f1a834c05b08a207146f690d1089a11247198e4f037e1f843f183f50c821a3473e85a90b4216cc1c28da91d0a39ac737866d0c920fac21593a31c9214b41898e530422395c3e28e810eae1e5c4b894a50d52389473b4ded80b6112422684510c4638cc73546238cce198c312864907d60de41bf830129a6015c03d807d00e239247278e6f1cee3a04720867520d239f435482730c463a143df833d1bd9188e0df87570626188c43581f680b7056c02d91199c6639ca0adc1c50cba33fa02dc44f08960fac7f38ff522321f143df900b201a19443ab842b1e2e016c88e85771eb206fc189867f20d2402489f807727463dfc29687c5201619441f5815b0eae1d1c80287f10d52513a834c7e30fbe1a3483491738e821c5289fced71eb206fc1c183790fbe402415082731af207dc6bf888b0df2529288ec7bf06f20dfca348346a23310ac88bcfa106f20dfc88b820f1eb137b63f087df0d2237b288bc5772af60252888ccb1194a1b2c61f50e7806e4ff2868c7e30fc20fd489f4efd929a3bf436646bb8d76001ca5250b3a03214648b950b18e563e1a853c05128e5429621b8e70a117192422894988aff01541c183710afd41b63228647202a057c7f750698fc60e0c1bc87df0d1a489414b871e8aff15fc5528262a05b1f9463d5017a792209267fc7e30fc20fd467f500f809a0934a1a4e258e8e38927b3c0310c8a561a741c473280d38be7a98f4d02be3d72712c7e31c4938ae3f187210e4639dc712c24f2bd137b62a787b29b8b11142288fb29b5f3fd42228e6e9b4f3a147f084391f9536667278f5108723d326bacd751cde3f4c21c8fba9aeb35d472f84431f6535d621a844f1cc535ae28085888f2b19a43ca4d679ea601a47e74d5f8fc61f840e283f30cd219026acc64b0a0a11ac1ff4d398ce619d47a84bf39fae3efc21c8e728e3b19243238fc889c711ac326871d09c52eee5dd84e501b21d045f2c09720492eee27280d90e7a1d045dd9119042644225ecc87b1e312f2e33293329777139406c873d0e821c84a3491190432086c8879103222639fc8c48673223a4444483860d222d2c3e1ac80ae85cf0b9c98e483d85de511a0bcc3b307160adc1ec817911910ba62f783bf24221bf444282e890571b843a841e981da07a23d4c7df201d1a9e6f686818d0a1a922adc3c90ff91056026824d03ca18949fc432385e234e2163c3a5266e542c38c41d18ab622c20abd52b161d047e3d58168808b09349874043849a3f1201ac681283d003e6f680350cb6195c32e87bd0f6a1eec0078043012e2f64022844f27ae1a9c3d487ab04122f7c3f2906d2b564232022d21b2756439a021c7b50f7a197432b865b006a003c3dd8bf31bda357c2278043086a1a140228e2f255501163f294ab2559010e0ab93d6801f010c0078ca0808737b401a865b0f7a1eec0218045023e07441a78d590f4a202c6ba41d1aaae497493084352956497a08fc0451bda196c32b865d0f7a1eec130811f2aae49749308e83086a497a08fc657008a1ed432e87bd179600d41a8834f1b32202c3d281d0808b1eec3de865d0d46195c32d800f006a37b41598685012e)))) (q (q (ReplayFast.packedGroup 6 0x10543e285511f7e3f2438e869f0eae251c4a2942b280a019c78894cb1cbe108c47385010a521dc438186630fca3f0a2a8c7c50e4219f4018800d0aa2532c35386490d76140485389671d0234144a2940512a13416390896d801a1a7a4a8c67d12a1259e28086490e4219f4285869f128a501472289518846239e29692128d771a9c01887210aa2532c3e2867d07da00342d085af0d761c0c2948ca88d7700343128663240a1aec37fc9511d011aee32487570d3e251c9ba942b211610141ff87710d7639da353c0310e421544a6587c5001a16842d7900b1ce619443ab86a711ba507437f8ca90a521c0c33190050fca1dc237fc5010a16429c77d46a78ca2003473894991df6140485345518f12106400685a90fbe16bc2b585511e2e14fc3068df51bee20146f945518b5200343c485af083215ac33e86490d3e251c4a29375280a019c2a8860d1ad6422a2a8c0971c91105631087210cfa00c40068ff51f76192420a8f1528da019a20acfbb0c421c840188ff500b6259c73780370c92003420a8f7b280e38943a093751ff23ff44a388ec882b16cc2d485a10b5e084c7aa8f7b240a38943128ff91e521a9a02dcd050c42016c39080311efe1d0480480311f4219f43f88551299639cc451820f082a3d622a8cfa10f1210642d483790fbe0dfc2d78f170ad60d0429f830d1b7910560188e25200a193401b800d0aa22394473937512aa501c37f847304d2105475445519b064eec76b405b9a0a1884390867d00620034324805b0aa21a7c4a3894526ea50144a980671e1e532c72b88a3006e084c712874104b63d2c7d28fa908e61bfc74b826908291546390867d00620034108821b0d3e2514a02895300ce25b44518e4911821d0473e8d830dfe1544720405b8c921c8433e800d1ac2084410d869f128a5014033896d11461d0402d4d618c921c8433e800d0fe21a7c7d489450e825014451806729963c3a4b6d4cb12d934160188fbf1f26086c1088e5f29ae3d324b6d4d71e11259e0238fbb0c9219f400685a10b5e4fb42908fff0d3e251c4a29375280a42940338ef728e63c52310c0310c423fd44b68f7f200a00343ef89671a0a380c404860d1bf5341600685b30b421f7c40186c30d8235846f0824d0939259e00687df1c0237fc402860d1bf118864b386211f8e34148088e251f0d3416324867d001a1cb434f8947128a4dd4a0280671e3a532c73e80371ece501c7578f8708ce093427582b303620362670cedb1f86018ca3f471b8fc61f7c1448f808c4319f400687e30fbe04049a8871504d21a3c38d89450c423d34324869f17e71cb47ae8e251e89188633e800d0c421a7c3968213012e23064608e768c43192432286208e3700c4006940500ce1c6c32486450e3a3eec7a68f111f861f14a658e2519c11c6e006940500ce1c6c33e8bf300d2084410981f7006a1e3404b85b30b421f7c7378e5f1ca6395c7128f290f8a39dc24e8e3d0ed611cc7094bf3801a3d3478494cb1c9e3d147128f291eba3a3c39694851ecd259e4b3872917e51c0e028870297e71f7c3f88ce893033e9410d8e7692cf00c44b3497fa00a25b67128f7e92cf1fc43ef8f7f1c4a40143928ce892a3084c7b146a788e63412277cfcb013211cc7594031806213bc3a4869b09d113be00684ef0d4e1f7c65987f11f1d13be350865d001a1f8c3f081c514161902018c65d16ba3e1c32e8b5d0062017c00687490d361a9c27790210bfa18342be8ffc8063025c01888c19c4a394a018c0971cee397c32680311d02397c32e87e30fc216842d781c511823a1434287bb0c821484737876b0a0a2d7a460c65d001a1f7c3b58e0316ba016e3f88e7c8063397c006935d0f82391473787b51d0a14cca60400d801a025c018865d00b646246ba87bb1b4e23044b18b5d12a225b473e897f1cee259c3e08e8092ff1f8c3a186e492cf1fc44b3496d812e016c8c488c1006200346ba896312a219745ae87bb1b4e1f8c21c8fc70fe225b47e4897f0dca3f0c4b3c72512cd25fe390874312ce3f0a4b6c09700b64624018800d0f8235d24b3c7df0fca1a8471b496392c610fc21c8fb692c739ac2198e5e92a3025c02d9189118200c445d89509183025c02d9189001a00c432e8d750f76369c3f187e10fbe07147318fb308963f3c5ae8fdd0fe2230434486410f8255f45c38fdf0fca3f6a460c09700b6462400680311aea398c6cc87c712c51a6e41785b30b42230202dc0310b66168434d9019105e016c460ce250086127202dc031012e003434d90191aea1eec2d485af105e18342c4856b0f8e2304a41805b23e636644a88e6312c7083c7ca495192a2394a460c031012e003434d90191aea20bc306837106f21f1c1f4865d0f820dfc17d81e31c6206ea417c5b30b4220ba34dc5b30b42230434d882f892e065424a469b812e00344608d750d3600c402884f706fe1d7c9ae93430cba07941b8860d105e0934aee81ba905f025c00688c11aea183434d803100a213dc1bf875f26ba4d0c2d9837106f2168424e8257105d254621c8f6e91831a6c018875f26ba357c4ac86850f9920be1f481ba80b716cc2d0805b261e125c3a1849c8d3700c404b800d0b4216bc34d809f130235d234dc3710b420dfc2d7878312fe149202dc3830b660dc42d086e109361d24131403180b6025c006837106fe) (q (ReplayFast.packedGroup 6 0x251c2958dd7094a3b7c7c3865d006e1c840068f291d5e042c8e984e31ec218041078ffd0f8e3ea2295d0090ce64fda211c0a108d605c4000882f001a375c2528422818305c400080a1105e14ac8048f870cba152c808846b0c9a00347948eaf007a00c446d88e11096210c0608e7d00be042c04540c18cba3ca475785b30b5216842d793930466528476e810701360302295c0a102e20004417854b202211ac006872f1bb9108ea508ede82e3000441780a10846128c295800d02e2152c802872b1bc9152e3f18d5a8a5714ac0508195000220bc0a7854b08da3a4a2a5c4a3000220bc0068dd68a57000441780a10e96108e251800d0fc61f840e2865d08462c9c32044238cba128c00687e30d421b940b88f831e523ab42368dd682e311ac3938e0681430004417800d0fc61f843ef81c51f6e02847df865d08463f0c37287371f8e128c59386410d0a05c47e5442381423efc0008fb70fc61f7c21187210e4e287c7e3442380023edc2958fc70946108a295c6b701423efc32e80011f6e20bc3f183830fc20dc40e286830c8200640f2852b1d36098c237873f167d14ae0508fbf0cba14aa211c0a11f7e19740008fb7105e00346eb846f084514ae7948f6e88473dbc7948e9a814300047db882f001a19cc0508ec900b623ac4a58f6f029e4fdc7e1441584263d320a7c7e30cc6093c37640a1829e3e4c10d80a0829f053c00687df2942397c1098f4d00ea0b9428a8fcb1f8e05c63f88de8829f00047db84a3094a3f1c76485151e9a084c050d4a11cbd016e03184a512f900fe1268170806300f4741400180b615b40188001007e3efc73980a126ba36e44cb8efa814300c401f8fbf00b615b400685a10b5e14848058505082a37ba01fc6730002016c006803f1cbe084c7a68f6f09de38947e38fc311da2514a029365130e3f2c0058f10807f00fc339803100b615b400087e1029e0284333935d04070bc46dc87868143016c000856d0ce600342d085af0a42028435b8e2511821f7c7c58505120e37bc4018df08143016c2b685af0b42148400680a11f16080c7c140a180b615b42d785a10a4219cc000800d0fbe028480a8e770a0a084c4838e751be23d7446b84ef280a4044379883a8143016c2b685af0b42148400080a10dfe0034101c5050fca37ba050c05b0ada16bc2d08521001a13bc0508e810a0a1dac6f740a1801a080c80e88ed128e25149ba94051ece360c75880a11dc5080e339872d120d053e4518e571c4a084c4c08f4b029e3eac48387210e461c6c7d4414f8ada00342d985a10cce4d747948db91de212740a78e96807f19cc018805b0ada000400685b30b420d2410d82111146397c72788c11c4a00fc333935d1e5236e4722849d1c7a053e28384731bb100fe72f83490ada3a0428294a91c92002c3e7400180b600c40068047007e199c9ae93ed03ca053c101864900023bc41088ee91dda3894484824d1dfe3c0c74588ed007a152a101c00d0062016c023803f26ba4fb40a78f930422035c7a64001801a00c402d8047007e4d749f6814f0ce6192446a9375128e1a7c000872d0ee23daa000c00d0062016c023803f26ba199ca6c82cd029e192433988d526ea251c34f872111ae50144c3850703ca16cc2d080011c7617f41018f8f1c4a093424e84ea840708441018bf2829f3efc77d850728023c5c29a94a90c225302000c5330002209a01fc05b0ada00c42d085af0a4200fc7df900b029e532c78b414f8a0a15b420c85a90b5e054c29a8563199d00fe02d856d0b5e16842908047001a19cc38e814f1f9200fc4c394011e3d00fe00688e511d64dd44a5803f1e0a108c7d582111ec63e2c7128909202a23b480e414f8ce6016c2b685af0b42148420c800d0b52535c353814f02a614d44c3856311d24ea435d88e70fbe3dbc2828e290a56389a473c00d0e3a19cc02d898711d6252c34f88e9275214d42b685af0b42148471284230e5a3f0ca3a8efe8d77016c0068673130e23ac4a585af083216a42b681530ac61f841bc87df06fe0cf43d9868b0d7608447d48f6b11da1dc67128fa48d773d3428294a8829f1a9ca6b805b0e3a15b42d785a10a42011c0a794011e120844787414f8ce6011c02d800d0fc61f7c35d94cb029e108c77288d526ea251c34f88ed0e424d5c78e46bba8023c42353c05b0ada00c43e442038016053c786872312123c720a7cf0d1c4a3c6a02dc00d00b6053c35d86a71f3a400410d82111cde3d547bd86931c4a24241018ff91ffa3e6c76946bb80623fd4353c00d0fbe18346598cb1100a32b2277c7410e35053e02d814f0f8a13bc3df902289df053c02d86a7006240343398fcb0f8a16843ef85af0c1a13bc78385290a16335c66a880519a113be04b8e850f8a1c74006870305de441c331823301321cb404c8fcb0fca1a7c4a3894d26ea184ca4c93df09dd1a9e3df814e8c431c74339946c829f016c0188ff5200219cc0a787b91ffe3eec7fa8649001a188477b8e7126ea251c34f872d1ff238947bd46219fea003438186631ff2154639687e51bfd053e3dc8fff1f763fd40068551029e3bdc73782ef220e084c7aa8f7b054a51f20a7cfbb001a16842d7804727da14847ff8551029e3bda2a8c7210c9252147384423808e053e1778dcd029d10563f2897e80b7016c31087210cfa00c400685a10b5e) (ReplayFast.packedGroup 6 0x1e5c296809482c303040e040b3812200d405980c104363ea2060c7e30fbe1a348b940b3810202ca048c0350d3202440b888a3006a00f40b081710e4619bc04881c303ba4dd410d803d0c8a00341b8837f1f2600dc018825b01823a5a0eec66f0e461914006948c838700f4322800d291a397c01e86450d6e00349ba942b006238f41268f29288e199c31182cd1d0214143b5861482e30584048866f007a1c8c322800d02e2251c9ba81c3014251a41018e5f1d0200c47388e3d03ba3912101c0a126ea00f4322800d04263d347b180311ce23a3c77481dd849a20f2050c7e10cce4d7405041c39ca60706a3490fa82e300f4322896c82c30244337803d0e461914000800d1f663dcc7318161290a00340188e9d049a0c8ca238fdf05de39c4779416184363e52060c467049a0364434944681230004719806d808e1bc400683830b520de4a6b833901223d4476682a100da09cc6c08bc1035203a468e40b38d32228a01ec001007a3f6c7128f7280d3287c7ee403d82b625fc01e8e251c6639dc1b8837f1302084c7ae8bb90aee02cc1968695240a16a42d78095107e159201ec1c5007a43443318f82807b3d141098e33118100d6417803501823faa01ac0351f6e00047e7815b1fce1924006803d1fda23b44a393750062137a01ec03d1f3200047e7815b00d23f9a01ec0011f9e056c7f3803d1fde00d41198fb71c7200343ea81611ea615dc03e8303065a3fc40b88fed12ae3dda0b8c6710eae19241f586a90e4623b4a248947128a1fd43f9894d26ea5294a4e86d10d9e070400381c30f2e11a423887eb052210120b0c0011f9e00f47f780351f6e05840ee815b1fce084c7988e6a82c3056c7f38675037e19241f583f5001a1f8c2d987e1070a16a42d081c51b521c0c3208ff11dea1a343ab8e7126523fb201ec0011f9e056c7f387e1038a199c9ae90d1007a02863e28202807b3d4c1088f98806b00047e7815b1fce20bc00680351d4200f47f580a105ea3fba050cfb708e6138a034c21b04223ddc73589091ea500f63f18fe8806b00047e7815b1fce3edc0068195009a511c7f581e5059a199c7f7803d05de3bd43968034807b00047e7815b1fce20bc28a40358c9239c476c93750c325232000c001105e028401a80691fce19240b08fef018200f40b88ea1009a511c0f2851505de3bd485288d726ea50144a38f770ce600343ef900f1da2360c7f693510e421a7a28acf99043639ac01f8f7682e3000441780a1006a01a47f38161018200f47f586490ce600343f187df00624dd44a38171220e0bbc7cc82111ea63ddc47684231fd905c6324803126ea251c2398fef0b4216bc77a85290a16358c70686c30d3d00f611980a1000200d40348fe70c9200347f5803d1fda1aa439181711d4211cc9b8803082e300d40008170807b00d4000803d09bf05c4750403d806a00047f58233014201a47f38649001a1f8c1c183710b520de43ef80ad007a11cc018826311b6108c4258f53042608447358f99008e5284768809b01860614a0081a928c50586324800d0fc61f7c3338f77029e3ca47f58ea108e600c446d894f05ea08cc3688fed08463d4c109821102c10bd633381e51cfe011c7cc821b1cd5058673593ed1f3101a60008035105e01a4060c14f1eed01a632e80350142000420c800d0fc61f840e28feb00d23fb433c86a90182190434286891fe23d4c6b381611d423f140b8c24d1eed05860df864d07da00c446b9405103e52043ab8fe30f823fba060c03500023fac0348fed0d520284326865d105e00343ef8019299e08cc0608f291d4211cc0188b49166a236c37982f4818300d40008f7680d300d400080630e7e3dda033c7e516bd018e3f186830fbe1c5201ac0a1000220bc00687e30fc21f7c0e280c1006a1974341864100b61c54031846b1645018e39f8f8280b71f8c39b86e4806b028401a846b08da016c80281951d51016e02d80a1006a11b403181951d25018e060805b014200d423680690ce611ac0318721001a3b0c2528ce080b70304050803508d611b40318721000220bc006814f200a3ab4794900f0cce3b6c310805a80c7000441787df0a964014756806326a23ca201ac0c101420004417803500ce3dfc2a590050fbe0584147810082c31c6c7ac864d001a1f7c76b9351275a3ca44728ea926ea00c2033c035000220bc00687331bb9018e03487e307060de43ef871502021a3c14b403581820284000882f001a1c8401a8063032a053c75480671d1201a628a8f45042652847294063806a1c8406080a1000220bc00687e30fbe1d54211806300ce01a48078e8f0426528471e40699d7e3a24109803f1c81019e324867328da016a031d0051d5201341268f29286a199c76b900b094a1f9470440358e4203040508001105e00343f187df00c605c43aa842309be401476b8f590c9a00c4147806911ae501401a852d0e3e1a2c806806729023c5c7fa81610f8a402c271c7e51bbd05867ac837906fe3e8419f820f02c239ca26fc0a1001a14aa211c2890d1e1c7a0b8c0a10e420004417800d029e14ac7bf406380c6129408384de81830284000882f001a1f8c0e2817101821c842119011032a198c3768eaf08da138c804852b8ce64832271c7e116461a84a8e4423818205c400080a1105e0034326846b084639f401b940726ea))) (q (ReplayFast.packedGroup 6 0xf61bf83790d0a1a2419f803d0b5216bc2b08e4f1d0a398c737830b0a6636ca01ec6890d0a05c4107805f1eaa209c7b240358002027c1b8837f006a42ca01bc9231eed00d60038001013e0bc401e8fef006a357c01b86931fe2191c3ab87e307e61f8433494171fda19b4166800d0e521a7c4a3942b0eee015e280804784961dcc7bb403d806a00046af80370fc60fcc3f08669282e027c178866d059a01540068aa52032140401e9011203a19143f2872d0d3e50b430a403d800246242338055154a00d46af80370d2619b49878233001a00f404c872d0c8a1b4499e869e807b00343ef87f1196500d60008d5f006e1a24003930f006a15fc7f34037800e000498780370afe3dda01bc001013e0bc449187c7006a00f48c48467006e025c0008d5f0cda4c3c119800d11823a040a087e50c8a1a7c99e8612806f000404f82f10f7e1f1c01a89230692001c6af83fb006e1a5c83682131eba3d8439286f8806f00043e38035124600dc000809f05e21f1c01a803d0e82003402385511ec5011e3e38213006b000404f838506f24c3c08e800725be3f9a018c757290250bc3bb4007812e001c0008031006a011c0ad879512464012023c047000100d60008031000e00d4023cfdb12463dca01ac4b70002015c0e280010cd2434434c80350002001c0384031808e1f8c00083f30fc219a401894171abe1a4c34484b70ea61f7c7bf8f871f1e42c402d4031800e00046af80311ca63e0c7bf81950d063a4c2708f8680631a640008031013d016e25187f11c45001e0238007012e394a01fc4a509463b7a01ec0570001001e35b84b70002001c02b80011abe1a8425b8754800f001c04086b7096e00046af803f008e1e5402d803d0b5216bc34186850ac23e1c7bd8f731f1e128c2998e1880b71c9c7bf86831f0d011e00084b700ad00fe00380810d6e12dc34c803d800219a42d985a10b5e462480c80570936228c1918703085900d604f808100630e0c1c283792202228a003c0012032161c00083712032145c04f837f0b661adc25b918922ee0bec98780c506b206ea000c00128d2001c000815b006243ec7bf4031806200040ad8007006a12dc417803d1f7e3d64235803f041e3e84050900b0fca2f9a01fc00102b6001c01a84b7105e04240858ed7201e3aa201ec007082a00d40188007096e20bc006846b21ce4dd44a3821304363d2c05093f70ce23d943df803c806f084c7ae40318002056c0038035096e20bc018814f200a084ca348f5c806300040ad8007038a3dfc7c182130cc643447a24001806a12dc41780010062019c7ed403180023ecc0188fd7006a001c00687e30fbe439c9ba8213128e3dcc7a8842311da3f72018c00700023ecc01b8035096e20bc00681c50cba00c47ed864d08d6501c46d894f008e08cc02d803f1fb9016e39394b8808f00047d9803500623f6c2358007006e0034326940711ae19741f587e30fc20714a6f94cf0032190434481c11ea23f7c10782f11f2900fe3f187e10d062c8c32040318002056c7d9865d006a12dc417800d0fc61f843ef81c5032a016c74e8fdd08da2c8c32086851b2a3f82003c001000e056c7b980070002056c731939304663ecc32e8035096e20bc00687e30fbe07140a78f291fb63a74326846b0062236c4a7803f0e421c9c034403f8fc61f84a5c8fdd0d061cfc59f8640800f00040038e631fae011c01f8e9d011a000403e8fdb00de34e4036403f807e02ca036c03500023ecc006806c816700047b94091894e3b3203ec001006a12dc4178067829e3dca003c035096e20bc0038e331cee053c729403f806a12dc417803e800f38cc003403d9ec616842d78521007a3d52003c06707ea00d400687e30fc207147398e7d1cbe1914397868d07d611ac32086671d02024471e80b327ee251c4a29375293a4ff46ac8e7107fe001c7378e451dfa187403e8e4f1ca60934a2382ef0f1501f6346857700fa0c0c9c1852d0a9e1e5c74240b39ce619d43388e4f1d0a01f44ab82e511450246397864512ea4dd44a3869f0cea393c03e89571ca5019e01a800d1c6639cc72f866f1ca6019c71e806d92ea4dd44a393f680cf00d472f846b096e20bc006900f1c82129c6eb403d8a0a1f947064035800200d4048803d00ce44647eb40678cba056c7318b5d00da3f7201ec091006a00f4000800d0fc61f842d085af038a02cc7d98fd707d6193432e81610ebe028477985291fbe39c428588d70382019c32041c18cda1a0c34286891fba3f847a886a90eae06fc40f416180023e540b080011f2a00f40e287e10fc6197432080011f66083c7b98f510d36474c7948ecd1d3a11cc08289c882e33e540b0c689041e3d42059c09102b63efc0598fa1041e3d6434a816102b607148688667201601f434a800d1cea141446e93a9111a15ea059c035007a056c04880b320121aa47df864d0142402c0b88ff51cea141446d88dd129e507439287e50d9a1b3c30a847304660b34a238ea882e3056c00687bf0856403478b911d0aee3d641898c8082c33fd48ff9116816702440ad803501823dfa048c091006a02cc0b08e331cfa030472941618002025c73140b3812200d400080b31fba084c7b984ef1ea102ce0488035007a003405980a102c24074396864502e2084c7b041718aee0c0c19690210ce21d5c34f8945293a) (q (ReplayFast.packedGroup 6 0x11ae09b8a2b0c1a00da193c2a908d500ae00c802700562c1452880d5137a02e409b8a2b161612fc193446b804200ec9a283710706000412e402b826e28ac00c802701aa11ac01583270c2604dc51585010365184e5a48a6f01722792280c64d006d00ae23589a7007214045a4802b036511ae23589a7142214062678a0a88d7009c00c80d5026e28ac403832713be2d1405c8a68864f00dc30680371d3e3a84304860526890bd6046895707ce07946c841c3873e11aa0a0c1cf220504de01c8047828200f60e18a3880733e1401e8039064e28aa01cc03d096e3e1402385d1023a3f0401c4047807a04dc59f804713b104de17a8b3509aa273a01ec03d1f0a00dc00c80270cf20a4406981368407177c30141378fbe17cc30486390c561b9c1fb83f3268a127405f820316f62aec3628b44807b3e1401e82910c4500f631c86330e320064013867301aa19d401e8613145500f609b8f85007a00da09bc6730c7218ac37286330e32009c00c80d50cea19bc01b80210b464d6c05f8501026e023430694528cf3188c7c24675844e18e431583a105461b94131466f8cde26f440889de8a033e1428093d08ce73e1401b862307ee0fcc2e88039005e18349c6466f9f0a188c7c2803716aa008401389d90c12140407d850100722a5c074860d1d9d193630485008c8b000412f428187320a0231ec00107060dc4151825e8c4718645154621a6920682050c2a30141184e3098b1910262dea309c80f0c2518761cf82be8c330504518880f14710c9e0a08327098e13744e74615a6e62ab2309c815163d184616095d08b530ee42bfc159284913465ed84d117ad154622290b88a9f1eec94d450182fe1402295c3d5053d128e99688ae828314ac4d3802b0aa227c42a78027004203ec319862b0032050415482a703ca4ef415384a301d215fc5f183bd13f115fe040857f22a20f9c3a48d908aff082c10980030e92452a251cacb01ce0ef45f18089164d05062a78027004203ec251857f1596039c1de8be3010205022bfc021004e03ec251801901d202344fc81418c66008425193bd0c560064437914d03ce07b40a08a0089470f243878a5909460a6c172836d20f915ee690848e8aa317f40dc802b8056008401385fb1a0e0f546908d008a9f177c2f18a888a9b03ac686454b90fa180a295ca190992269a0a0c3530281145e908845d01da12eca7d4515877a3752285d52707d114063ef95bc89df1d2427644e3839e4772270caad1222143a26fc221094f03b480144a5897a548a251c70f053911b61e4829e88d70d4c4824423873e108a234c2c1079e5522211c2c106a60bea20ac2c106a610161e1833c87ff1d0406e43f99a1a4de443843458f12159a196c6cb1d290c9e4ec84c916a90c8e1e791f6863f008400c943100750bd626584bd13910a460be85d30071096e1519368806f00dc505424b900e2caa101c203167e1b2c55b42038d821b0c5554161a4fa478411a911281430f14a06403780fa18cc31583f507e600dc0b081710d4a1d24050816107ea0fcc938843924f102860508161089e110c1f983f502e200dc3a4926c82e3407c2218459089e4b1a0b0c0a1006e05840b88749213105861fa83f3014200dc0b0874917f105861fa83f302c2077621a84412179070e4028a4083831ed49af4141873e41f201bc037028105c61fa83f32069053e31c86330c5618f40a78b69063e2dc20a7c14f101220145bd414f96fe203c5c341378c7218cc315863d16d22ce43608b708143028409b84ed028104de01b84ed01430fcc1fa8d75026e00dc0a784350886396c0504161a16e056e22690ca829f04dc01b83f307ea35d40a78e610141053e09b803707e60fd46ba8ddb014104de1f983f51aea04dc0a080a187ee0fe4050414187ea0fcc0a090bb219210cc86a414187ea0fcc0a0843f08964b120a0c3f507e64b2c21c92e0826f0fd41f98ddb1cd904762e895688143182c30385b6806f00dc1fa83f3014102ce2288e3e8143028485b843b217102862238435218d00de2278036811701a478c407d804200640474071837601be1cf8b0e80db03a42464069817253b202bc12b1e01011e25f8b54807b182401cc7df0be64d1201bc3f507e6115422192c2806b17cc6db40318d161ceca4b400d864e1532004c6ad0d5e0a72003cb4d151a03b456740058cb6371a000c001000e00f402b803d000e00d47f180011abe00340028fe702b61a143448008800b00f400380351fc600046af800d000a3fb4346868f0d1600267e78d67104e3fc2002c007007a3ddc003803d00624d7477a8001013e0b34987823300aa003402289231d423fac01c86450e4623b44a3894b129a21941a294b9000a04dc05c80090232022c78994011cd500c601e8007006a3f8c0008d5f013e0b340068fef0c8e00c47f6804711da00dc7f54047800e00f40008d5f013e0b347f78647008e3e644a3942b0eee1d5c7f8869304223d4a023c035000e00f4000809f0cd216842d782f10e06149402340318d1a1a3c3458fcf1ace00c47f840678f4e158201ec03d0002016e04f8783203100f60008035007a19a438185a10b5e149480c403d8002406401a87d30002057c04b8501006a357c336800d02b61a0c3428689007a395c7ca8fa51f3a3ea47d68f4b07da1aa49b281bf11ca3eac32587572949) (ReplayFast.packedGroup 6 0x1dce0e381c523d248cc1f1820924c900ee00b801f004a05f4069803a880b07240e583a1209a3f041c342d38fe61ff45c1417994ca298c4018a6a82932c6c58a88031641047e4d1811f0692052451a839102f220f41d9826d87b220f41d9883a82f327ec51a8149100e20443d48a2c8293047c50181c7002e007c0e283dd07c60f9c046805907ee4d3208fc11f0faa005c01481b10291047e4fd87d5036206bc08f8179038e007c01481cb07861dcc2024179838a27f40bc834d074247740e789f2823f1f540d781b113f618b400f80290c7e0f941ef878b269a0b4c3c3811f02d6101413689fc8fab1f5451a48439022275a3eac7d50fd6280a41fc0e92ae51f563ea8a02905f1e346cb47d5934627ec41787d5107b27b40d689e88fab0e5c3ea83b30e3627f41a583d9107723249968f75142920be4fd88070f5328f42f9871b2a9a1ea41d783b1157d1ea61cb85f30e361ea442d88cb07b20d2c4fe47a99e322ab450687a91b6d209e0c28199036510160e381cb0809047e40f85850be2007c0149501023e099a40fc635003e4e823fec80b16ed1fd600f80251a0e03f23f9c80710222df23f5c81114591f564038a3c8f9f173c2c3860e8f53161c50d479582ee17b43ca4797948e02ec52a479588ba3cca136c77913f605e63c5826d140605e49a687df08bf1e5c51e417984da280c4f487950052005c3bc8149003e1ea451e83d507a605a44f689f508be286c51a87d70f5e28840ac81788f5f17dc431445f838e04c422f918f230a288418987a323291ea6136879994061e5e4038a3484db27a41ca82b70f2a00a400f8797075a0f1c1e283c902d228f44f685ef13ea071c4d18d55029e45940738885229e44ec4cc826d06261fda3cbc78b269a28d43ef8a3d002e27a4012880307d228b415480d313e6268c05b8e968f2b0d343bc89fa8f17071c0e280971d551de600b80290396071417c82f70f06052a3bbc5f32a991dd62f185ef0bda387a3b9cdb1067d190632093da897b12f4a7244d789b2135c2608bec898f1dcc26e84c717351dce5d184c919911dc63979114812315dc048476d83ba42da397c01b00220352395c7d70b8a22521fcc3f915451c9e2f284c5083612ca391cf750992562a35dc7a10e264c9a011c023003a1aea168c2d11af91c562f19164806f089c14b934b006e0972270c5f30ab512562fb87f888e7494490842598b8e04c42704247848e09641c3430d8d0a1d8c2b44255aa6209e2129c30d061248da031d1b9061646b2002c253000a1a0c01281c50396005c316863b2976095439180630e321c5424a872b0ed60f94397872708e6275c4ed881113751daea00848e88e71264074847316822cec4088b0288e712fc8ba916b08e643f2397cb5116ae2044583472b86de51dc15983a301a51c9e5498a99102229ea24ac1c90396009404083870f1e168c2d5817d0b6a02fc086849517c23a644e38a8316662cec3ad8ae8851b03cc4e94253800a1a0c32b94bb04a5095614682b107921c5a129c6ad0d061c549ea83d300c6195c37286e704a60954a01934d0c721ff42cd87788e4701ac14793d5055a0ac41d0899a8e3b18bc1aa82c10c6218940fd471b8f4a36ea37fc07727451be6356868d0ad11b461bf837100020bdc3c346cf81d2117425f892484cf17c413346cd8bc63814301401980323da235dc0191f191abe00c8f248d4f00644ad469b80322892200c01908011a5600c8daa8cf70064ad6467980322aca0f9c01903e519d600c867a8ce700643d4466f80323f32326c0191255191600c959a8c8300643d74639803224e2319c0191bd518ae00c951c83f700640fd462380323a9a30cc0191ddd184e00c9574827b006409e457d8032505a2b4c0190c8100b600c802c8a170e7c28545018bee1e8c3fc404980921042254d49b06824eca24bc0010952125c79544a98002085c1088f22892f085c1068f4a85a700041698f2b1e7e0b5c77342d385a60b5416d8ef088d700047938e93046a3e0a02fc05f088615f21fbc0011e8a3c9c1058e5287eb13d42c0852087e700641e58227058221e40c0818323ae1dd4016807319e90de61bd836d05ed0cbe02a930f29a252fa125c685023b003c352407d8dd6198424b403d839e08ea01bc0190cc61e62013c019065e00ea010c01528a9006600c8a2b0c3200f200cc0370042006403e87df011e009c306811c804f009c597824b160101f601b86090c1a18149a2817f00f90c9e2f987f8823b0fd41f9811c863f0f3c9cb40478786011a17ac353278102461e282a326a9011e1a98250804f009c515804701210a464af9437041252d20a7c1770fb20f046d2413787924d7a048c027145618640a7403f87061912013c0370c12009a015c43d08ae42da013c0370c1a00ac0d780370042009c30280fb00fa4d1450c8091007e3fb42548ed0812300ac1fa8fdd01223f3a03ec027004203ec01583f500fa04dc5408b2715e2271209bc3f507e615a4733958d1cb504764b18fcf1cc6112c7d94039a306000a015c137145600ac0d88a07147204dc515802b0522201c520402b826e28ac01c83f707e600ac27285d1023a125c370876c805700e43158021003200ac18f873f05520bd218fc02b08d600e409b8a2b006e18e43158019004e035418f86090c0a0c9c9a286ed06f20dc43aa87c707d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ec4db8779011e03cc3618497900a2df207ec01705560f941ef83e7038e007c0e280fd269a02360468eaa81fb0aac00b802501a60f7c1f285a107ce274c4ec89af0c7618d40e3801f0b6603f438f84970e8a1d2424d87971d1e252c1048e96892f125c4a78f5904e63b5a2d0c5a10b464d323bcc2ab07ce0f943bc49d995a62b5c40289cf159d274e15583e5135e18ec31a862d002e18fc01289c7120a0afc069893b13b229244e949d985560f9448285ab27e218fc316863b0c6a0afc49d8017004a271c06983e7135e071c0e289d914e2039c75e8eb704123b124ecc6f10442276452184a714b5276605b89d391d23a1a4dbcad31572299454c80b701ce3a1a4d7c9db135e26c43eb839b13b226ec409880713a627844e4871b1356272c4db817701da51ec90849d9936226bc11089db07ce0f7c1f289d913c2241415f85ab13564e5c37884a71395276640289d3139f06c43bcc779023d27260d68018938f05f41d18904929f253c7d482091ec1271640989d2937b07240e283a904c926d690889ca909713d42c0856485f30be44258b20934f071c0e28772934713d42c19467277e158a3fcc57722551ab6a8695450ff10cde3a986ad0ea90cc619b8331070d266e3348702814f029c07e42c98f3e0b241a04367801e0d9a4c3c5c908ba16624c0c2a5269525fe00a801102dd25f64068975900a32824b6c261013e126233dc3550cf5259e1db945a91b7132446d46d18fc21b42123c001048d258e0bf95a883bb110c0ee40b3889202ca4afc00127c522362e7888c861b072c18647378e6e34aa133c58104cd256e1d090328047005401142f587860bd21fac5cf07e911a61aa846887070dd41c1403f86e200fa4a8c6db1e75253e0008f3c929b000475c494b80023a32182c3b706090c3e1db830e86bf23441af432187960c824a3c3b7226907ee1e581fa8cf70f2c33d43bb8bce0eea4a2c24f20cd08761c5821c8f1f0f543c749398bca52ca495c39b1dd5248605d95828cdf0efcad2464586aa1912250c3bf09410bae00082ea87070e0c337491185921d9a484c2271b35241e0e38f5a920b07240e587df07920e1a476cac101da2c1a169c3d3070d052616981488f532bdc3d48ae4880b101401d48eb876635cc457481f838e072440f48e991d203ac0748a7291d32b240738a8491cf1324a8448db81d641c246bc5e31d45228e1ca8aa28fab071c0e287d48f2f239c3cb48738e2a039c9a4481f87a6228a357c1cb038a0e9417b446b88d62b7200cc6af0b0a047c00c877906d21abc51a8807053e28f200cc0190d5e28d408f8355100e28f43fec01f005214ac0b4881f0acd1fceaa1860e80330d2435788d7023e0d543d187b90fe62be45c183af0ffa1abc2f888d7002e00a46db801911b6052c43c47f3869217c400b8029100e1fcc57e8db7075e00645a3814b10e621e455e40198c7618d4316863f0b9e00641fa48e7816e02e455448e59aae3c2a43cc1cb038a2482357c3d70d5e06ca421c2ff0f8a0bda3fac7bf0f6e0bf2357c45f0d5e17cc086801f00521fd40b7848e8d5f117c1ea863f07ae047c3ef862d0c6a072c0bf86af01ba235c51a801f0052210c690848f11ea005c01280d3003e023447280b710f123964088ab491c313cc12c48dd869e3e5a46dcab910e62d0246bca6511ae204453148d794ca0f5c00f8029037606cc2fa880714d634843fa83d503510afe0bf82be91ab21c474848c187660ebc53b48a38e1e0a62446c5f10b02183a43ec7bf2535212e4028b1a8f53204457c446b90262b8217cc813101a2e0a15fc7df07aa4d32101c4c90405094e5398f75159103e64078b14807700ec1e383c301f20da40e581c506b20be417b8253057e071c03187b50521094e00f938a80c711ac12980632361094e1898253244d11ae935825323710afe01d83c313f903e615f80f887c72bf44028af281f300ec1e389ed00760f8c01d801f078e0f1401280f9002e11ac04689f3038e07140f6886f239a039c0e789b488d700ec1e18af887c70f144fa41a38dfa03b40d142bf857e00ec1e283c307920eb43eb83e302ee11ac5718abd15fa2b5c1cb8221056e217c43f871513c111ae40282be87c70afc01d83c9078e201454e42bf823e289a0e0c71f0ea100ee15f803b0fbe047c0e08ab9157a201455741c18076071c00f81c10d6e11ac38083f6838300ec15f811f07c607043de8f8f0fbe07144258b8316da2b8440487f1039e1ea45bb484b80760afc08f83e303821ef47c787df038a212c57181cf1e4d212e31d86350c5a18fc0e2880510061fc456e8b69039e1ea679c87371e790f8e01d837107d10afe01d8371057d07060e381c51efe3c9c1068f44811f2ae4557880f156900ee3c5808f00760f8c1d1839f038e005c0e28025023e212c55c8aaf0522034c4d788790fca201440787a910c62af455a873d0381212e1d18017004a212c06988789097071c0e28235109521e60e381c510d34424812820b220500ee0e481cb00760e1a047c08f1345218e8f6923504164282425d065107b477441dc20f23991dce8ee90910416489a047c02f269a18ec3168017003e1dcc373883b0e86023c0e381c522b120ee1d18017004a034c0e381c50f160f8c3d487d5a2064424104910e8f53071c0e2803902164244832820920f51e2e00b801f0119) (ReplayFast.packedGroup 6 0x4e6c0d0462d82ee0fc41f78599110e067a315c807147d0c1e183885e8c4705dc1f883ef0b32221c43d81a1020e062a30cc5cd0b92295a309d4e1117d16861f883ed02b2150c48d8887115d15a61cf941a896302dc36282e11d22446c43b83e710b2448c10a8114892f125c07580e71a7d125e6c380e91a4511ae2ef88c911a24de448084b10b16180a22fc13d035110162648cca88032f9c25d8bee87e70edca9743e387de0fc444a414b88ba068443f888311e221644198475021e10e4256404b8096345c0a543df890e395217cc6e104b50bde05d8221113a24aa176c2211fed0b6e1108f49118e24aa0f9c1f31bfa203c70142bf857e42ac10591f4857f0824107906e84db475410a923a84a7089c15041fb86e64d3a0f9c809100637ea0e5c7572921001600286408393001437c41c7800a1c720e2c00507e506de0028cfe832300147be4179800a10020b9c0050d2905a6002867a82af001433c4149800a07ca09ec0050ce9047e002864c8207001432240e1800a18e206dc0050c65024e002862a811f00140fd4063800a188a01dc0050c3100b600286128053001409e4025800a15a200fc0050059006602a80ee802f117449c40078dfa137a002c005000e00ec1d08017139e005c002800707be007c38089a700760e841f483c700520f0c0b481c7038a0a4482686b7005e241400c8063069a1ed488289fa80330f8c57c4017800a001c0e3878b07ee0f742024007802e0be400387a302ae16143fe40179442006400b8007023e0d541a48a03118228d41c883d911924cb44f688af13f9001e0db8017011e00140e3801f038a00944b7817904a6207c081886f000e024c40988ec81272b4c0768b56803318d400f9383002e00140e381c50522024c31a862d0d4a00143c58019103e117c57f8b0708362c3200cc005038e007c0e280250206125c437401781b600640bc8157002d024e00281c7038a4784915820924bd005e0028017003e024c4d387171405036e04780db02f200660d680191405036e00b8029057e0bb40c8408f803e00a4070808f02f2055c06d836919f9036e0ab801f00520afc0b4408f81c200140e381c9003e00a40e2811f02e60d540b4816f0bea34842c28149035a36dc00c808f10f20e943e18de304b9023e002863b0c5a005c01286ed01b6023c553826d223505ce08f80e1000a071c00f80290396071414882f705fa1abc1b483a70f821ed419f801924b6052416d8db70bea17c40b942db800a005c01280db011e1f52070c005038e0714070878b22b1038600281c7038a03843e387c10f760bf41a18063023e2b943398af881c300140e38017003e07140709187231a082c049904081c300140e282db234611ac07087c323d9038608c87bd038a00140e391cd00ca242c8f7867f0eae0382235c1c5000a477434d82fd23da0b5c23542db8b421a6c0e282fd0c7e0b6c235c11f08d51a6e00281c70f6a0d0c03189fc8ce7204c579463f800a071c91a820924d1168600281c7038a1e2c2d087c310c516863b482db039607145018a3513f6204c17f83a70032289a235c46b15b1125e47489cb135603b44d84157879e055a1efc00503920714a2c803a851b48741469255041643a2146c219041a4222136cb1b0d962c0a129ca7b1532204c54641578f621e94ad7890681fb0e2c47540f9817a522c748408f954e293405e8b02811b17c42c28db6800b0014046845e800b023c00282a71405023604780050392071c38783d30542007c0128d0701f5001604680f9011a00145bb89db09ba023c1f282a3157203f44e382bf14ca2d5c54c85c12b01001604680fd000a0afc1f280f9011900160ab808d101e071c00f81c5004a275c58a8a9307ce0f9448285ab01f62d447558aa127e203a40028ed482af204c046c1c7002e007c0e2828d02ae094c1f383e5011a2412129c08f2a9e0a3c1e987df0c5a005c0e4801f0052009438d811f053e1ea434d8019149a2c544dd8b1b160e2c342e684cb04a605cc53d80e902b23ad449f8673154d094e00f80290af5055e146814907ce0f944e7408f811e094c1f383e502ae273c1464157811e03f40ab8253811e280c3f58a34836f0a3407cc1b7102603e20dbcb1b102a2dda0abc08f038e07141f383df07ca24142d593971d562a840028ba8811f023c15485a10fbe055c1e786e70e3656bc0db41578b42023c37a825304da055c4e289da84db0aa415f83a90375055e37a88c104a6023c154826d10260e44546815702aa2d32136c8e9011e0aa412981b7092e1bd4460863f0c5a18ec31a893b038e2b4c5a08a9915f22d5c5b684d303da1c8c8a880ad0e8e26f2129c6f5139200640c28a350e2e23041c883d911924cb41368253136109b646083910e2e0f64464932d0d861c5c460826c8e2f0d3c4fe426d872209b237ac08f0552280a373c17d07524d32361c9b51355168604782a905f1125e06886e113790be63cc8a3c82f30be45b9408f8c7618d431681c70c7e26bc15583e707be0f94047817d03564d3449d88e91d7e25341048ec681fb125c5c1880916ed023e15583e707ca274c4ec83df135e18ec31a8017004a034c07e81790e2e023c9a685a115722e0c5bb80b70dea3aba2d0c0fd13a626bc3bc80f3092f203c24b408f8c5a18ec07e86e7002e009406989d3135e18d431f817f017e)) (q (ReplayFast.packedGroup 6 0x1804441861310664d84339406980d20c6c2e0817507e20fbc2cc888707d611b414f8a7d16120f4c28d43eb80d205d418d85c107de0fc42cc8887117a24c41f588af150e26b426486030ae629fa1f5ca8b16964d8c4e843e380d20c6c2e0817507da0fbc295929b01ba341c08f87a10de2081c007846f07d60f8c47d84170b7212ac26489d0882f01a40ba831b0b820f8c47d80dd0de24a6c3c484170c0219cc50b43eb87d60fb47d88fd50cd23d3c1068f2e88df4e0c2188077091d0d8e18d85dd07e20fb41b1407d8c6a01a418d85c102ea0fc41f786230fae0e7431c87a5021a56bca25944d0b4e176c37888bd0b320f8c438888711f6062c056850d08de2c5c54a8b53242219cc25d8ad1096e2cf44ad951700fa4d62237c10d0bb6169c2d287a5289a512c1e78a590e161c1c237450d86ae2812237c069063617041ce83ef07e21f5c0ba88bd10e2062c4c18931121a18fc33c87690fda11bc33d802488df1adc3b480ad00d20c6c2e083eb07e21a8c33287d1093a15b4301850d08de2cda33dc2c927f234ba33cc7cb0d462444012463f82f21f2c351827f004918e603486350c461f5c18d85c102ea0fb41f78ae708da2bbc57585dd07c623ec31f86010c7212ac37880dd137203a453c463f80d20c6c2e083ef07e205d42368aef0bba22f44988603099226e2311cafb07da0fbc3d2810d2b5e512c2ed86f115362de45ac8a5915aa484407686228c6b0c6c4098a368c331e9c3ce802482ab039c30c406980d205545144623a73212d21b1c159115e38d42a3415582aa27aa066d4570acd031e06380cd003d055651b815506c618d22dcc3d5053e2d2a1b1c5bf0c0226940bb8363142d146e9088ac282ab055418d88050c7e16e40aa831b03562a6c1e0851a8b7305542dc831a8a37188c4ee431b80d228a20aac51b00d228fc0aa867906362d842368b1086371f5c2df867b0636203c5b1431b87e20fbc5a589d10bbe132418d8603159a24c468388bd02ee2a2a33dc5bf0fae0fc41f683ef0bee1e8c236880f162e5534280929b16122b0c3788a7d0bbe03b40bb8705096919e65b2867588da2c720aac15516ca19e433a8b788cf31e8c2fb806916de0fb41f7954d0a024a6c5ac8ad50cf61bc454d85df01da12d49cc81a08ceb01a440a8b6e82ab01a40aa881313a90556409839100d22d840548adf0a562a3c1d987b115ea2d3c1a581548ce70fb41f785df0955191638585008c7f01a4530863f149e204c533463f8a36297c31f846d14d918fe0348a61100a299a31cc3ed07de177c256462396b2132438b451b93d601a4514851b0b7e28da28dc069145217741f883ed07de188c3c4851b122a28dc3eb889502ee18d64f7881303562812319c805146d188e51b8069145220144078a3f145e4a6c52c89ef13ee285c4d283bd01d61324319461984420fca2dcc80d16390c6e1f683ef099203ac30188f90959022e0f6831a80d301a450285b9036228fc0d7808b13dd105e1f883ed082d022e51b808b14461f5c0bb85f307e20fbc2f489eb0b9a166444388af021a27fa2dcc069140a18642dc81af0c4617345948a9b13ba0f04361462382ea27bc3ec83f107de17bc44a887f0d5e269230cc1b113d5022e2c2808a8c270ef431f436387e20fb41f7869b01d217b41b186128117022c2dcc0691409022e31c85f108da06c404584b70c1e16e40d78619134a133c53f8b29165a54cc2f783c1073a188a30cc64514a5022e4d2846d0c7206bc23386190c6a29b40458b848c6b119c30c83eb07e20fbc3ec863502ea02e423a88ef11ee22f443d85ef176e2a6a31ac63507821e2a045c3eb07de022a31cca0f0be236dc23686388c8311840124639945e28fc4018a368c33186453385cb168518b63c483268c5717c442545439c6a150a034c069141e18e431684e50c82269451b8a090c5616145118587143a17d42b683ed07de1c6c94d954d0ce6285c10389ff0f7e27dc262924701d6246418492a68c83269450b8a09098a190231cc62d0cea174427280351b6e17d434a863914120ecc33c86c38e2e13145ac46798cf2201c37c4679898a285a31cc71d0c7119d60348a0e8c5b18b451746418dea27ba316c811146d01a6233862d0cea01a433c84e90ba6284a31dc42927461894008841280d31b0c33a85f32a9a18b4034867b0ba6183c25b863b0c8101a633a85f32a9a01a23a3c07b274118ee4f78a170e8e27da034c67b0c761de403484cf148a1e2e34d8a5c8ef319ec4d689cd13661d1e25c863e8c772c944e1863b14a519063208a7e8ceb19d434a471d900e2a6a33ac6750e3a1d1a357c6af13dd1d1e5968a7f164a0ed407484bf0c651c7626786f9076a201c38bca9b0d362d6237cca9f16b61bd61d9869a8ddb1a4418046958d2a278a373c01129a51b0e0d686788ceb06b433a8b2d100e2ca2357c06d142d1a6e07486328d2b201c4ee4645899e26a2316c6450c5a28fa33cc9a50cf227aa316c62d0cf2269233dc3b1076629d233cc069141118b631689ea8ceb27ac03489a48ce7210494d441787c6105a034c4cf00d118b651b85f30b921f5c2c2810d035a27bc1d98a2313fe17a40ac862c8c9b013c9a34645900e28da320cac5164a18fe07686328c7712fc03446399426518454f4635835e06c4522406987d60fbcaaf85cb00d118ce1f683ef0bda) (q (ReplayFast.packedGroup 6 0x30ca4dec0e91b1513ee27d84fd2a160092065c0970071004e06580130a71224e1a78892937707b407582788c2b17042ba8614937325d456349b592062174473497592ea538a4d8c97d194525d64d889b512ea06149b649b788b2113485c49b5901a204c4d88cea9367117407689be92d725ac40a880d102638da4d8c5fd135f14ac0dc49ad8dc225443a686a1004926ae1d2934093531e0435187d2934f2fa425d8bf080f713d42b0807b28cd26962ef845d097612b24cec6f11a19260e5e384c117911ebe2c184f50bee1e8c3d78495267e15824b6c5831b8223662c187a711b1254e26484d709ba37924a7c6310c4a1e9c3c387c8929b0134a19494b819e25b21bbc3771739099680c951504c90b4e3ef822705a524460c78910927715445cb4939a48642e4107929e9257213c9cb491ba9922e6248cc3a902fa0e1ca8582270e3d24562ce94d49223076c8a49420921b1b8c36d8024920f025c03f47d5aa061f52482c71f0e990bce3e482f30fa11546aac80b30aa24b0a47bc4d9099237a2476c35b0fa523ae26484d31c15117e1e8845e91d313ec2b248dd813e536429048d989ea05e430c840921ed234626c84c909a6375a2b5c56b118751a491293549183089c152825c917f13242698dc8913b024c31e41178e1e045a444cc35100a30ca14cd385100a2024673400d801a1be4031829890f30384385813690df16243e8486381d2188242bc0e90bda01b43798dc280f301e414b48558daa374a425c0b9107f35a4aaf41d781c24c9a0eac1d503ae1a6a3b0c79b02ad04963b0812509fd20de9a982ca905303a40a5461f81d2187a0c5c3950315208e31493b6903f1f3412587d2903b0a8c11383a104b609743318703013e149a3fec72f28511fae27295168c03135430046c38bc61faa34dc69b0d850cee19d887e8b2f165c96047eb8bbe34ea3eac09f09391ea60f68279128e1bc43c481368f33570478c4717901e03ca255c4ab19b9187e49f8837107d171625f80e90c3d153e42a88572b72216c1ae8aa28957108c5cf84ab0e2e32e4403881119be336c38d85f30eee32ac644812318be33141d78ccf01d613142e2854f185a17b422d454f973e32ac66284c50eee317c07585f3024600d4272871b2536047c0d682070a9e1efc36e8c110eaa24fc6238797928a1e2e04b8d908e2f0e4438b8c2d100e337c38d8c89076633143bcc8dd1ee91c761a783d88e2f201c4088cdf19b61ddc0d68cc518be3044382c0eb097e02e431946f98fc24f1237bc3d30fbe089c71880d1075205f417382650c523ee402881e685cf05f41d480d11c620e1c17382648deb3c2c0758ffa82df05bc9e5406980d22072361c06911851abe03494a48d3701a4414469380d2208a286c069289d12ae2118b9f193612ac349850d03621ddc0d78c1119be30b4662806d10fe216c5db8f0b015a0be4623450d99b606bc61681b11822143462380b71e1621dc42c883f198914360d78c2d07420a8c6898c89198a14343ad46938956326c2118b9f19721a4c0d88c11073a1ddc66f81af185a0f0435746939972326c2118b9f19b61b040d88c11017217246628f4117b223da255cc9b084612ac34d81b11822173462f8b9f035e30b40738cc519561a4c262893f188d1a6e5cf8c5f0362304465c869b073a0ef4357cd77198912ae2118c9b19b62e7c62f84ab19be0f242f984e1021a322465595b3012e07b4044869d0496421a34dc1af18591a5605c860082d723640b544178eaa1adc06d84168d2713940d785d107420aa4349907d09c21efc01a469381fe0e8415486e106c61d443aa816d0d061c7c2148201012e1acc98f807f0a72097c06780c911124064094801e8cf71d4c3508fd886c70e841b1467580de0a9c1d086e1044e0be456d87548ce70aa483e463981be173c2c38297053a1484347870902f118d6110892a8c674c8c5db462381d2577c036461fa6921232309c6e101a2545a300c0e70222215442b932d11e253c48b2442399b2108c66e8813193516e615289088b430344ac8451b876208847608db48847108c66c446f856e224a211c42319ba168428d8d0708dd0fae15183ea8b433374211851b173e56bc1038c5f08de06ac60895af191217ec2ad811f198a0c6c35188db188e0e84154907d03da1efc655923124561104917451b99ba201466f44bd85521872211c1b919b2108c2378cdc884706d41d18b9f084630b42f18cc5099203a425e8c8926fa14360448caa897b0a9c6894423884606d45cf8c2d097a0aa462f8cdf188e1c5407382211106331425388a50de20fcca258c88897b0e8c5cf8c5f19be039c1e48d1301fe3224ad990068957200c66d442388463362237c80f19b5108e4028cdc883f03b4250422d845a007a023c04722ce0bd21f8c5ed07e1105e20f87ec87e31bdc0769211273212f21f7c4bb07db117490880ed0dfa53ea0b7c01509fd048e2c38db680f3048c03c816e87d70d64abb43e3844e0f4c38782a514b24d5436c87630d26024c4c043638552344a18dc69108dd0c0e332840e80fb1e0c2114069863618cc51f80690636203c51b40698c6a0c6c03485dd0bc6177c2dc8a7d08da2a2a034ca2f00fa0c0c31a83e300d20d8c3eb86350ce90d8e31a87ef00fa28bc18183e300d21f5c40c899d12a62d645b28a9b0636187c2d088af06c6) (ReplayFast.packedGroup 6 0xf8c169424384860de21f7c37b06da0bea1c2d571070507163e88341067e1a849fc411787de100408b8c95101a554c660410382060e140e24117822e100465e846d1012330208bc3ef022e1004281c9c31981100628184d107de140c08b88eb100a1002281c50307de20742f0c3d1138916f629589748a070fbc08b881d0a0625f44368ca28a070fbc40e81ab0026045c29686510a0633346278c19065a33aa281c5bd0fb217844028c4d1996305c05d845d1d2a05d474886c910e221dc42d88bd10b223cc49987ff117e0454227850326ce5262384c6f10e121fdc0bc8dac93930dac97e481d87de20744e48c23101a205461a81171861272640e89c788da22224e2c29f053125be4028c16903b0fbcaa982990bfa06e440e8ba70026313c05d83ef0bfa0a9c2108c9107721c8c66648c18112419240ec013100a2e9462680bb0aef1714665424786b20d5c1d083c523ae230412d89df103a091c00a877b05950d161e0932d1322154c246815301be11f405086f10aee0d143fb44cd98963a4460a4421a79a344a0b1c96f02c507161aa81c4801b089c46091d70b5e00040064205876e07b410243ef87de11b426643ef93a2133423683ef19820fbc2668421138a235c9b5842111b633324e2c3ef174d10860098c4e847b3a4405e823c847f0e6c36587d71d2202f443888771a8e108444d823e8a2f178c28b43ef87de270e4028cbe87df270c26681ab07dd100626984009387201400989c31996313446d8ba49387343c67d82ed175d0fbe2f088050fde332c1f78888937b073c11b49b98d821b146264575996615d466b49ad877e30724d3cccd18ce484461a456b8faa527a19bc3370ad5148e1d48522930f1f5c4c345638ac656aa43cc62f10f115a61e1856892eb25ac6e847178e421c5a4a9c0130955071e1e581c686bf0e341af4939807e3db20e2c3a5038922fe2e08602899b133445f8938899b24e425dc4cd0976329a055c0ab003d23ae47589a6917f32d42648b98906f22fc41b49399272254c4098c6492a7315449cc975127220344098ceb1026253e2fb8c33197e1e8c4d98cca927325d464a8c2312fa328c2fb87a3127125361f88c96927326cc64b4909986e3a44600486d901a204c2958cea906f2f3c25d8bd08df308943c08024812300bc04891d68d1321b40da456b978a2ed40768bf08027004c2b58651974a20145d34067ab62019a2b5c46d1371158e5dc947d0656159a131c2630005148e71880d1138913f61139267044e270c4ed44e78baa1024291420184025434344874c893f3e4458943178dfa0fe2131d22d041a4a1a122c3c30df107ce1b2831683130a8c11383a103e5024635b824480cf25bc24f82fc802726e41d085fd08da004c033822707d60a8c1e2895b1a2606d40bf85f909fa02443df818908fa02842be81a90e1a48120c4c8670ad502461d082270546344c1f583c502fe13f42fc8091031107ce12d894d04bd06262fc83c501421fe40d4409190ce02442b1406780ce160c00989b908da0e8429685fd04c61f1c3e087bb2bba0aa404b810109da254c0f9818923a61a2427382008313062404480032106437c86e90db049e40640df867f0eae24e43f8865121b21aa428644e782ce48f2131c013137211b41d085fd138e0aa41b195dd06b2098c3188625106e54343a989ad09cd20de04b89d480cf20dc00989b9074217f403395dc89f7039c4844337866e039c4de43379a8603ac693406793720d644e383a1106e344c00985fd00ce1a8c35087bd036a0e840bf85f9078e13ec4f1856480cf0d641d0846d04c618c4312894f09ea0cdc273806713590cde3a980678d1a019c2fc81b484c70cdc27386e10e9a1c7c313822b04c6097c06781e683e717f40f98dff100a38023d3c7d113921f4a15fc00303130624854820b2471062610a818884db272c15f826c823b1e9c08e42178006279410b8209249d2796959820d247120de4dc82a9106d278e1f0856093c324344d549df8546089c1d0950504b527760338fd893b7127c12e425583da09524ecc5b109f90246912809093af18a4372c6310d4900261e282270742096c2d780090dc924260748d88920b16fc2de8cbe866f1d4c19b871e8fab039c0758c28802726e44e382a908da17f400984bd06ea366c27388d1012e275a009c9b9138e0aa40d583a10bfa1f5405783e901fe0dd46cd80131c36025c4844013812e26e44e382a907421f541f483751b3623442fe84e7035602bc1b1846d00251f564dc89c705520d8c0d585fd012e24142c18e1b0faa139c48480ff078a219c461856702e61ef43aa47d59c36175c0688e310b421f549ae899b03b124262eb858309ea139c29c818f0a46543cae949059372271c1548363035611b4482890911a217f427389b9012e0aa423689d7939a022484b490593720aa44eb86e11c62366c2d0870304561d7c312890493af025c4dc82a90bfa139c46880138026104404b89d5139a46a410086890aa1152e2f1854b0e2927564e6808913a235744e9cc8f100a32424e8cc67139f201463249cd9966201465849cb857e42124e4c6670c31271e4dc883788da0a622bec3c5074211f4050883726a64d44a09857c906f0f14113911508fa007441b49c584ba16bc38149c3a4ce1c022d7c2630cc6097227ec5af09fa0e1a4dfcc31101e)))) (q (q (ReplayFast.packedGroup 6 0x30f45ca82db192d03e636083790daa1b2c07c8b890edb0b6c60643798d8217cc0d6837918362e34073871b187630fc2678c4308ba1c4e4d98ea50f4612aa1bcc3910fae088438d837905b618d444b87d518520c3c642437997162e4c1bc921117351b066508c6507621b0406e86f1035a1b54110852b09562e943628cca8dab07cc5c68c43107e2ffa362c45d01d612fc2f2932a8d8331341d88ba5186632c405d80e7099e18844a785e909551a564038cc08bb7201c6274379a65a23241a7880884d7001c665423b801232ec34a823b055209ac1e2822719c617245d08379198e06ac1b18c1303133c6405c887711e63d0435b825b03121dc21bcc0090d2a08ec1358cbb174202a41548091044e0f14617837919ca0f042f78cc71eea03a444188331a1a1bc423e86d90a9d0de61d0837884d71a5465d8c6119c609ac5d081ab18263c6405c887710b25684663426b9976318434a8009047630bc5d0826b19ca374c44188331a2a331a135c3631916318415483c908da3e240b695b304d508ee36280090d2a176c6248cbb19c608ec5d081ab18263a4436088768477312467186cb054e30bc5d080bb0842322c0e7823b2be2225a360c8f31e92331a2edc6c51892318411085db185e1a541c98cbb039e1b040d58c128bb731246308cbb0d8a0ef40bb82210726338c3eb85db19160adc38988608bb7338c2ed8ce51742374c36a86348e27226c31a8ba08d8302f4abc8e908d2b1a5464e80090372341cacc8ce48d2b327465d8c6119c60e4434a86c1290e322c362852b19b2331c2f280dd0de20ec41a58ba10a9a51441ec46c1993a56bca434695993a318436086950d8b31dc0548ba08d2b0e445d08c8b069630bc1d883d911924cb434a46c1985e327463094870bb7512c08686f1198e176c22e8473097232b234acf75198d12962e586c5017a3a44a7384a48c03374c12a454f825e277a26ac089196513369088cb489634b3497f844f21ad128e37f82e087e3442c0b8876c86c3000c86d8219260d0b8634694690535002600480f3174100261f8836100120b8465e8c41100633040d8871b08da302c6418cb917323c2c0d788710946309a170c3f100121bac1b082e118962e8c0d884cd10ee23cc4f542e1900606c406c82e1174e313c60c84d509610b8636081b103e606bc2e483d705c21a542a789270c022e222a7c2810a9d1a560d881af171e253460e454f971a306c61b84d50d290b869f986c1036207cc06c83d722360a3c14483e721fe443489182e1124e2e240748c0c85c31b042e48bb710ee23cc1708b8d1e82310a170c20905c107ce0f980bb01722ffa23bc1ed187507ce5c480bd171900261b0800903e609560d78c2683e706645cc8cbd100633049f987130e3611b43788c59190632e40738254801306c40f9854f03e62e8c1b08c151e3221c499683a108ee33a46e9848d18c6037c1e282a3044e0024689877088ef066423b454f835e30c223bc7131396318a0f9c361100606c423b854f03e61cd60d78c3483e71d8c26a84e10f124fcc37886c107ae06bc4938c1d1e3202e438d887110ee308444f88b310b225741db81ed022a1cd413b821b03e51d8e0d78b8a8a9f06bc3898c3488ef1b042e484770a9e215c5d380b91831153e9f983c90de21d8c4a6854f01ce1c6c2368c050956095612a88ae929b300478c871b08da21c462984a318bd1d8e270878927e61bc40cc8b8f077a1c6c236876317264ffc441888103da229445b898d04ed11de0cc86c107420a8c3898ba71832135478c83eb1a2602e4438887718fa32446a3932d11e61dbc457876908ee335c66f83fb07e9215e6338601174d1d8e38d846d172622bc5cf47138362256c1518091044e0f141d087df27e6138416987110e260c943b180250b5e1cbc3fe911486c30d846758ce7197e2e940d78c3310ae332a1b0cce7197e2e940d88c170b96253462689b92aba0e6411e887106c206bc99689d51865253665f8ba50362305c26a83c9129a31942a78975835e30ca2a7c0e70172153c576494d87422e949f986f109c21f7c65f895b0546089c0d78091064a332c61989e9191d0fc64ba93ef07e2279464a8c9f0b921b045ca894d184606b46038f19017221dc4798f41192d25365ca84d50e3631fc4a6954f192e1bc44f4c45d26c617b407494fa93cb20444f289e9186127ae7a48cc893d306b460a8cbd1746557c43b88f310b221ec05c852b19b603744f48c632b4233224f4c1ad182a32f405c81750b923324a21845d0bca261c23a84f109e60fec66985cf0b0e052429049e58e3632341c88ba3075e1de466443f1a7de25d465083f118661c6c0d68c17071e323c1d78cbf174a2676aaf885b11961c721f8cca112ea4fbc6738cbf174a332c1f881390bda03a463288832a9e20cc4ce42ff8cba0bfa4edc1ad182d27567ba8cca93974844664494d929a31524e1c7a3064d26660d68c3492eb22146518ce911d720446754885910a200c4058ca0910b327c4038ce687c71a8c0124205a9fa0812002c625000909f61a987a51a26512c13e86b307c500163858004903b4cbc404c38d07620f62045c8b701151ffe1d08672838b0b041e787a528960d5452c87070e1618fc2c481c48fef506417e46c9910a2664707407987aa01e424744018e1e512ca9643e3909e1c6434782f486f3) (ReplayFast.packedGroup 6 0x240d880f9010231045cc8c0b197e3c2c438932d196a01b412a408181f2020403781b102062ffc5c6823d18720f041ca8d771885040e04081b101f201bc15383c507ae040c748887711e607cc3b181af18663d2461441f39d2221ec4c7887711e621c44c8932d0732172c0ba81f301b217bc1e0848d01be0de46bb8ccb18e21b2c2e18d7d047e330c3b4821f0b0e0a743868bbb0e1214e4429878486f3263c2e58175174a2e445cd86cb0b8635f422e8987173a1da423d84f10b9e161ca8c41039712305c6068f4911de4cb4036892681f302040d8877719822e9c3b88c4e81030de40d8808101f2040a118c089196103e61e080f918ca30045c78173873a35dc62d40f98bde03e45ff8b8d0f32313207cc231174a03e45c4408182e61c6c0404379988231645cc81b118160de4660838910fe18021c4c85b1e1632fa1bcc22127e61bc465a84a704a908f60d78c1a8463459443f885b11323a4431a8c168103040c0d8817303e60f241188081176e21c443b932d11360c7c908823d18850c7e62d8c5326c62e3a11ed2110c6a2e6a118cbff18022e243b68c1682e7313c6338c1919d603e61cc86cb01f104e618f8ba4821f1bd45c4410387ae06bc4938c1b183a0e641108c330d9608f2040cc4d0102235207cc221047902065d28ceb18ca31340738230802f08ec00480f90102040c64a801718462e540d68c070172325c25f845d1942172478c887711e611d41fd887102ea1ddc65185eb0fae22f4278885907a20a941138c9307fa022464c8639021d005e0818c95172a1ddc65183c1002e0e241d48c071aee325a00bc7770206328c1e085ef02ee32545ca8ca10b921f5c64b845d097e03a47ba887f1106225441984f1095a1064649814b002e05ca081c77706f20a9409c83b50d2a201c5d28c33035a305c1c7955f10b6232c1ec85770206133234ac139100e04e42f783b5174a332c07484bf08b7116c65841398eee2e9c66684bf027230d40d68c190172557c43b88590d291b261d7871c8d2b1ddc26a811482731ddc5d384bf08ba33ac1c885c90fae05dc1d985ed01d204e46bb887f1106306444a8833075213c425684191966052c20d8173815a12ac4c085f10b0a05cc2b0462d869e0d4463446218b9e1492267c6c9115d020611d8081192a316465f8cb5173203ac2678c270d2a32fc1c88c5925361c6c3c48c830bb7259c4648304899f316465f83910762201c09c8cc1265a23241ec871b069e320a24fc6a30dbe1d52182c3b10e39020611d808118aa32845ca83051846325c24f8ca31a2a23ec42d8f19124d127e62a8b9501d606b406e852b180e1bc4255839d061f17941fc4305972a039c64b845d097e17b423986f10dfa328c2f9871b272e31fc3898b6684b31dbc12c4081847600240408305010220bc187431f897e332a040c081063e319c6328c1d171e1c6c0d6839118a630041d7899c863f02042ed8391063e127c1c881ad099e33343828c18899f0ec438d852b2536037425587890de2133c07585e50d8a34341fc836511fa301445b8892899f30344ce8c84893f0c7c1d88c350be61c6c07f8c290faa308435684bf069e07b41ec914d22a223243a0862d12cd0c7e1d88ba717161c6c94d80dd17261e24378834f03da0f64464889f1166391a040c3b30102319c6328b8f0e360e4462d877918a502061d981991052039c18f8391010212dc07f8097093e11742f6813908e61454441932d0de220cc46483d909aa1c6c4e184ab002e0d3c640449f994e333404485f30e361ab464281ed20610206414831f0722039c1d9819901fe133c36a85ed02721454310932d015a23241ec834909aa02042f9871b0d5a127a36acccd0be61c6c3568c8503da454218fc0e7076633ac2f9871b199615dc18f8138861f1b5441f88070fde332c18785eb01d61bf41ae83f913b520fe4038c32905f0c1436a88071ba6220c4198d151995133e25f84cf194d20a60cc8ba70be61c6ca4f8b9b17262e5c389c45d09721c4a18fc883265a229446483d906ba0fcc13d8c8f0de20c7a404c0eb0c651bd625f8c0c8bb72e9461981ad182e212c66545c58de211ca2bbc34f191d13361a88c7a81f308ec00480f90eee13342bb8b95187a17146038e9110ee21644908c928b8b15dc61e8b9501761ddc65181ad1846171464b45778eee15dc2ed8c4e8aef1ddc37a85770ee2201c60b8e9110ee21644908cb08ee333ac60c8ccd1d22539c7a445778eee1bd405d8771100e15da3b8c77719d633347a488ef265a04e44cc46f5974e1b564038ba48d830d441ec4577835a15dc61945db900e3132251c4a308510bb615b882e81f308ec07c82ed099b32541bcccc1100e32fa176c0f905da31546338305900e3192176c0f9060a328c5ca8c3d05da325a182c0f9060a176c4038ba705b63332182c3050daa03e4110830f17490c160d680f9060a313c60d8b8d1ba6220c4198d1518850c1607c830504420c3e6758ff719950c1607c8ba71716001c5cd40f981f232546208c5917320ec41108cbf060a309c06e81ad196a1bc437a8c0a860b1f5c1c6822102ee039c18788c910121c6c641830509990c3e18795b9079e320a07cc6c10b9203e461b8b8f0d9602ec1bc890910ee23cc7a08c5a86f3315438d8c53075e2e3c2e481ad183a315c2678c5b0bda20a207cc6c101f2)) (q (ReplayFast.packedGroup 6 0x31414085fd18d6037494d868b0bf604349fa954518d207b41638c790e2e31ea163c3a10ce60aa404987b9246a40b4919428580622e440628031050a30e460188db18e10a160d58c6a850300c4136cc7b100a31f20edc98309b213246ce418789ba24fa09ccc15101e305a018c4bf03b617f423681ab01ba1bc421185dd027211ec01884d10af617f40c38717182e32fc66580b9136a15320c3cc15197a02e41ff403181ba17ec2ad813908f6213c35886270f420f540bf87df058e0dec0d5861d00621bc4086820708da26ac140857b098e17f42118359050a1e0c3bf80ad1e520bf4095851104da17fc1ff8717182e332c0c3932111cd0ffe60a8cc91012339a142c5dd0bfa344420e86031262227c1428717199626ec6474285999226ec6464281850a1daa09cc5fd08da108c2ee81ab0b320ffc09c8b990ac22e8c1408b8c827317f42e18717027232f22e1cc4d182e236c66543ff8356342c06e86f107aa187423685fb0ab60c6c1ac85fd023e26a41ff95c30f0215b403385890b8a170c48d893a8b872344301855112624de42e145c5a31214643fa45c3994e153465245998bfa17ec2ad80dd07aa1874018813f055915ee5d18577901e2e9220ec5fd0ade3e8c38b8cd2827f0f5430e80dd08da17ec2ad87a127ea0d640d5839f023e26a41ff8589027e0c848a3946b0af50c5e11085df01d61324a20932b114e162c480820283b712fc06281db04c732844078c9e83b756bc63f852b25360c6cad78207023e1e0435185fd084603743f781db0c861c8464b81ed246a48ac918841d08361a7c4a489a110321f9491986dd0cc61ce441b826283b74a6cad78207023e1e0435185fd037614ac21183170556447c0ed8d490aee1efc2cc8fbd1aa516662b98c928aef1e0448894c6897f12fc0628577033206ac4b7936e8aef03144d84561975a203c5d741658bf205fc0b287e308c2340a28dc5b32bc912fe06284cd0ca2236c28d8805053212fc650451b91b60a64627847b194513366668805199512fe23d8c4c896b1364ab1447b878e12f223ac56f19ad106640a881319cd0ff6114899282cb17e43c1858312da13d446c87c902ca4ebc2b043f98ade080a13fc79f04fd0d7610188f90e4d031640a881319ce20342fe8ba518f631944368ceb0762108c06e95af0bba332c3788207018a32fc2a686c512060d74469857707b103165d28ccb07ae17f40dd80dd0de2047c35195af07f231340ed80c5012e16247d18d5287f303ac2bb851a87e7322c672878d19b10fb632f935887770ef4a8343b58f4a512c3e587070e1605e21d4d53729be1d321c4c2bf0e6245721bcd4970c4a4d621a2c21322850cf60ac95eb1f5d0c9615b81ed115e0564af542d1872e1f5c4c282d0864312649e184090c810ba61749077243e084c8ed42db861e0b6a18fc20b23210c5e39d80dc85d30ba4106821921190ba692b820b21d9084617483170422086c8444317a4aa083c874430f861e26dc258430f888e114c22a90bc85d34af48578213247d0b8686b8ecb0882431a16dd1cf21a909ee029841284ab438c988821324a5091e254833c848b25fc3774189872608840c4423b85c24e820f9c3bf2a9507c6117935683df54c4a2041898dfa0eea0b9c81d2421052e0f781f10d3504e666482db1895043e3ea8c5b01d2307207cc2db188902461e089ac81172ff40ac8c0481030e741cd8bfe802f179c2f58cc4801b1c3c52c87a11fb10026004823b002e020415481af01161ddc0d8895b001a32fc6138cc1196a302c5cc806d10fe01bc42d8c6f176e2ab40568cb70b0e091a006c1af011606c44ad800d0552089c1e2809117fa2e2c6198c290b960622048c95b069206c411383c50eee06bc15483a101f217bc1e0806f0272052c08780b901222edc438932d115e12ac2c28344821f0f040a585ef181a043c601845d00da03a41768883095620cc2f8858513b2343425686f1083227720a5cc8f190a0954602413980de17bc4ad834903620aa45d28b8917262e4417682b704de12ac5ce8585068a091c438931a812302e42e583a1055206bc3bb83c50362256c07c83c10bde332c09c80e9029632c2006c2a90122089c1e283a1001a09143fe86d906421c3444e40f9844e2e9c6668ceb183217b4074839d07f235dc37883b90db20034648408b835e022c62c8c27173203e46608dd3110622941b18c83196a07b433740f9811631640d78c271732039c1548091077a0e843ef93f309c21ffc3788789196a0d2490888831102229445b80f919060d642378c6e81f30c9410f827a811706bc1548363011606c407c8c1d17fa2e2c6198c290faa0e742f5831681f317bc1e080f90b9207cc0b98799181a043c1f6417382e6300212ac39d1aed07ce2f781770fb22e3ca4f8b9b1726123422e82e90dfa220c44385990f121e3441984f1095612d42f885852a35022e0d7808b12ea4e043b18c35183a30a41ce93f308da1f54378830f0955022e0d88363035e0aa407c81f301163c64438932d063e269ca49846d0955022e1b181af171e2e6c5d38b93242213843ff846d11021e241a493ff011508fe647878d19b907ce6008c19181a043c9f9845d0bda171207ccccb0bda03e2081d48f22c903e65d28c1718ca4594073887f1106216c4528aa311460d7463d81c307e6323a040c0170476) (q (ReplayFast.packedGroup 6 0x157a096c1cf04421f5c1db82b7069a54ec3f2812c8abf15bc470454586d646d225dc5dd01da12ea192c34d064914be60c8bfd180a30040d18c0c8a47313c4028c4c8a37274c444826d069a0bb41928c6687c700b41f1433d915e32149088c52864b0ef4192422f83da0cf209ed525027a08bc00644e38e7a1ef409b43e38ea21d5438383e289af305c4028c1884b313cc12c44bf8a66249218dc31b253512ee4c3852f134911d66328ccb09be3132239c49f023d077615b81dc883b1a8c2cc433d87720cf220cc5ed08e50c3e2b6830e825304a400440058c5e00121fec90500110a063128878824f049c14040c981920ff220ac2a30af9077e7268e7f2a6e511c0ef440b92264a3a16fc12b2669075e1c981cf069a0b7a09ec70f1eae04f432b81d6845b0d442714217829203720fcc4610aa907761a68994831305d40c441c587061ad20b8c04f2a2d05962da851a82b70ebc698413d8e1e1d42047c06305820d540e3808f005a0e0c145410d985615bc616401380260432021c5bf0b763352009c2cd002617f4021806f0371043602185fd03720b340098043027a26fc2fe83c5138a0a64255810d098e056c2df880f1746323466483b902b21c8c36680ad1ebe10720adc043137e339c6658ba5191e08c43ad413f87820ee4648413d808650fa09dc5dd0d8501c601095d080cf0a1c0fc822c80870b34009804307d60774166801300860fac131404380e20b3400980430276045c3c183d10bfa1bac1318299073e0d641f485fb01ba4a6c2af815706ce019c27582890636003c0ad81c522220842021c2cd0026010c09dcd0700de038203cc13f117d010e166801300860a6406e828f008601e40d582b280f317f4166801300860a64ad7807102ca123c24583d10f0604ec06e855f02ae102494d800f051206ec069835909da131caad95d7042d010e03885d50f060b3400983d10bfa18744b585bd01ba157c0ab8043081201e409e84f91e8d01e603880dd059a004c1e8855f02ae102430e87830bfa01e40b889371c2e21f429343f180c61442038c3f1059a004c03881ab0566077668380e192fa0772038c2cd002617f403885fd03760b3400985fd06b2102c14c85fb0ab64fd406e871101c2003c20a85890fa5102e16685e100250fc6166801307a218744be82631a0e07766758813194505c6166801307a21874a714169838e1e043be8169070600b4031828a82b74c3c28c82fc828f442c1f8817103ba056a09dc5d50816051c4bf813b0a5110563c0815701b90ffe21f92ec86631674a8943078f820bf217ac2270a450ab67da8b6a838b135c2a841558ade15cc654412991a2246a063c62916d501e61bd82c100f1010e15e81ba8027004c2ee8285006217f41ff804311120ef414c80c706c606d45ee812903d6105417a81530f12067c4408831127a051666a880519ad04a61de8145100a2e9c0948c4e828b0ef45d28c4d0253039c38a82211fe5031e14c888913a6056429683311106220445288b7018e0aa40f68129100a08fc5d280e7128d04a65d38155189d031e2fe8359073e14b430e95dd06e6385c0638fa3100a11d2063c359073e17f4aee861d06e6385c44489d302b20cc49968931077a177406385bf100a180c47b8ba6818f14b46758cd5047e5092021c3ff00620a1400983590bba14b42fe83c9021a18740b682ad038a12f407f856b2b661e243d081b5060e0ef4198932d126210643c185d71ebe051409480ad05fa1714021930f0b7e1f4c294856d012e10a4278860300fe151425d80c702b2320a20cc331110622941de852d083216fc2b0856f190e12fc622456186624cb44988881116e220c45285dd0c0615845c984c9190915860ac87a888333e8c2e14307984230cc60d83b70fae07b4110839b097e453c75d9137060e2282156c031050a0ffc00985fd137e04341e4861d06b206d420c87831ebe051417e824d0559106629684190ade158220cc331265a24c42ee84190b7e131c301441999aa2e9420c85aa8b8b2e9420288728b872e9466a84050b5716ec2a545758c5218943d945619f46203c66944a9821e527a20ccce709ba2e92202c40517490cc64578715172507161e4861d0abe0d6409b87070e161cfc8098024821b0e7c3ef81c50219098e20c8262802712ac0098560862f339c0f48cca80270ffc14280310bfa1a24009846d0ca215d425485bf0b760cc46b683171c5915d62d588050ae916ae6658575000e3132254c5e322ca4cb449884a90406379c4028de88b331a8439f8745051600922b0c3ff0062271a288c7510ea60efe350802c862f0efc37e831689b30edc61044bf844254ba254c4d90a9511ee07680e717dd089611287a30c8a140438386f9004a1a8c3e444698b7e16ec6a243318b7e16ec70a427d8ade09f2191c3b904fb0564366410d88d20434191827d0b560cc2142cc51006217f41ff8359183a178c1428c6318ca201463383c908da071462f8c5b01fe314c0b695b302b22e3c08784c9226e44ec107937c87ff00c456341c58f620712163c5bf0b763632062c4a9082900c601880c518c60a164078c64827f245cab240c5850a00c40628c51035630046328c5b0bfa11ec09f8c37065a316209fc11f08f61b7409f428580622742062c031018a31520c3c5c1030d0a063b282ca806300c45c882850062) (ReplayFast.packedGroup 6 0x17742bd80830e2e137460b8c4d1996061c252807901be32fc2b68fa3091e085c20482450a4d020e0028069035611b42558ce70af6177494d80dd0bf64fd401e8157001e0b342638c151896157c19680b700f2334c2b6821708121f4c29388df03be238c0a0403d80d2037437895af035600142fe857b01061c5c6478c65027200f46264083991a318c09c803d189501a6236943f00d205b406485fd02361c5c26e80d509560f24002808312b60a8c17a84eb191e30cc0ac91b281070014ad980ff137e13ec6478159226e07b4632406982360354236943f0956032400283572896256c37885fd0e2e26fc27d84dd046617740c28ccb1466319428b924108321c5428a8873197e0d94111858b0b2621fc4418083010a38c4061854b106604ac42384b300d214d40bd411b800a50fc08d8c8d08da05b406a84ab01920f2408f895b05460d2417a84d118620ff465e8cc90772056472586cd0a661b3a08fc0052b66125c07f8c3102b244dc0f68c628237035423684ab01920d5ca25895b000a125c00286f119ce33242df835d195d035606a846d287e12ac06480050bfa046c38b89bf0746323c15b88af10fe22ac6658c4d069a073c18c95a707260b743c480ad02564e442ad411b800a30c400280d5191a0adc23684ab019222bc441932d106624c408d83491b2e1e2409b86f10bba339c2638cc90b7e180c07486be8237001467385bf115e4cb4498887f115617740028c4b098e180c0eb83190ada2332072c71501ce0ef40f740d58bfa10843d2944b06ae11b40648005059a0fb406a8717062e0a241a18021280207842fe84ed07110356a2580050f4a0d5c2fe842108da0b3426f828906860084a0081e101a9038e08894db033903562fe84ed098e0afa064c577000a2e8a01ec3b7056e0e540ba9565016e088443888771a96227c44d85950fb61f74a208277046e037c07180e5037e07d424781d502a6046a002c1bb08da12ac0028d072b5e081c08f86a301ba1bc494d87890356032401e83a105521ffc36f8473069221f43dc80d5036a30146068c0109ce07b40758e42836b17040da8c5318ca0adc13781cd18b9035612f82610cd608a4027848901a907361ca82cd039a027c5fb857c836b170415483a104060edc15b839502ea139c0f688b51e8606d2101c5c1190a03ac1ae8c80807b06ec00295af01ba1bc494d87891a0e06ac01e8bff180a0034600403d81920014ad780dd0de24a6c3c48d07040630dc629956510ee21d444d88ad0079080e1018c43187611dc0758e4309cd080e46d800d190903260dd80051a0e56bc08f929b0f1206ac87a80c907420aa43ff86df06922e3c5c4839502ea2e945c987d7056e0edc23788b5036b216c42f86b90315032600281bb03562e240028d072b5e05d41ca8ba517262e3c0968b8c807b02dc01e81d70fca3192006c20509cd00160068005037617f4a2583570f4a1c1c31f842107ca0bda006c5fd036a032452c8789037611b4255800d074602bc1a48b8b1c962e4a064c1bb08da00345c58b8f09560c945c9404381d6401a006d43f03760e8c1e482810086175c10180c914b21c3caa682a7015e1e6c3de81510b4a00343df8384819306ec23683a30086080c0b6813b09560f2406495b3058e307407f84a918a60d340ac913907ce44ea163c2c7080a0c94264851501123202163c0ff095230cc6108c1b072e07b475d812c8407512c1ab8d130e7e0ed2064c1bb01fe010c236813b09560f2414082a906c605b4ad980290252043425480c918b2316c60e8c5308ba056425f831881930c8c2028325190612ec6474029819238c40148429120d043607f812907fa12a43018931265a0cf41918c1c808706ec236813b09560f241d182810086100452c870f2a4a0a9c05787890f361ef40a8813d005a12dc41680f90c0615bc0868319190d03e64988933265a23c407c88af190a320c61d8f49191d03e66138c2918663d2460d4043837611b425583a3008603e42b78c5c81f30b1c0dd846d095617f417b80f90406316a07cc931265a0cf460e404385ce06ec236813b09560e8c2fe80f90bb20bdc021856f07160432021c043099230a4202c32519090bde236944b06ae1e94689873f10dd010e17b80430a950bde2348603126624d44878859185230ac27988e7015a065c095850f0ede30ca07cc4ab025220b425482f70a963e8c2b78cb701f2330a17bcc33184e0bdc60d42e7837603fc23684ab07920aa41b195b302aa04a4416840518ba314c1738c1c82ab0aa42fe80d102aa025c2c4915a880b03fc2558129105a12a4191854b0ade0e2e1928c868647401c61042e78ade0c8a0ddc7df0bfa2b1c2958d07023e56bc94d80dd07aa06ec25587890de20e2c5ca84ab19420e5c3eb862918aa325c63f80eb076e132415b8405192a1b742a68c3d05ce087c235454d81d60884235c5970b2110162ee854d11fa22dc273438b90262e941c585dd199610146478c65075e0d2c07583d9043a23242cc846a86bb15cc1ae45ab87161b022ccc5351071139e1a6846e897705dc9088883110e20cc25d44c189ae273426684c102890fc6273842d0ef60fc2260c4c10c2915f636992168ad70e5c096432d997a3324673832d18950c5e4df8c4d062e319226fd44b0de256bc4df8c631896137c664456198f2203c63d455f8ede))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac495925a83b710a4458868d064d01c638d8cb2808f0f0c1ab839f0582011c038825083af065c153818380f204da0bec0a9026d058e3128e1c80eb0ef407381ef2925016602c8ce680d713943aa4059974633246468c31182a0cec9b1402782c600bc35b838106de01648eb825f298a009c03a83eb03d901660c1817f01f6058c008807500d63944ac4805882c70a8c15388df050e0a8c0eb817d0b6a0dbc2d1837d005e1adc0ed801102c63aac987849d0011076e19c81da82fb0dbc0be837d0651075e15382870546060c0bf933111be075a0f6c05903da004401341ed80b213dc0efd4111ca1076e75594cf1755075e75594df175507561d082a92ac1073624a8428800b00141f9405f800a017a0ddc0051b3d06d60028c2e833b00146244197800a31820c3c005102d05ee002857882b7001440d4155800a33420a8c0051939051e0028c76828b00146454141800a339209ec005182504ee0028ce2827300146564137800a2e82096c005198d04a60028d92824f3dfc10c8e52822f018c1c1829c821b34d44018d3281f31f843f180248013001400440e581ca03ce1e9925a81cb1d84aa740e186d252f206ac2db061e0354258844b25a9035622b90ac81933cb401240a9800a02a205dc811100e353a05cc177072e1f5c15b8a911f5d02161d88f97292501e600280f280d30884250403f8de62faa009cbb300263492018c4fb00d100a61d9815a802703ac0738d40800b00140148262800b004c01f8085102600c403c8005002634b2042c029006201e400280131a5101e60cc8ac70053004c01480050ac100a60098029007f00141364029802600c40028c1f010a001461c802908020a12014c005010a01e423684ab18720aa41b1803102760f2413480292b6631ec0868c71097631ba014c03101fe00fc1e4828108da0d8c0aa816d2b6600a2042c031000a307c03c803f07460f24002846d050212ac042828514b21c3c1539525027a02bc3cd8fd9096e138c1c181510dba31ec1fe8c71017631ba042c079000a235c637803f074608cc07286f127e2166c08f81370f3600c413480ff01ce0a0423680050bfa02140ed8872810b00b42d3859b074602b4af181972a2e12741f384ef0a3e1f4c28c858880f300145c8403fa87e00c60028d070061001601f8005053100fe00280e1007e0a9c06a8079010a12ac4a981170bb20b341d180c8810b021401f82a701aa06ac1d18d1300f2001405c85b90a060ff40a2888913a604fc269827c8173021401f82a701aa06ac1d18d1300f2001405c83fd028a133407c83f8817300fc15380d503560e8c68982cd0bb202e206ac085000a03542ef84cc82370d5c68989c90841035600284c0810b001404280e0819f354c29b904f2356084c8d04085810a00fc00283c5054e0e8c1f481ab0692033c4a985b900f2140c1fe888909a60d8c09f89d302b20bb472586cd0a661b3c66640cf810a00fc15383a30bae0b3403c80c9823e025c0028523139a073c46040b9823e14b40b680050a4622244e981cf02b2468a042c005010a03844a985dd007e0a941138005059a17f44ad83a106924f9c1b180790186140c09484cd13a60adc26b82cd0b82228c05c887710b623cc4998845117e1adc2b68d85039a097a061c36307420f14152822705f21b842ea8675019e122431e8d85070e049c4948528810b001426b800500f2021443b88590a4601e400280b70192201406184b51bcd030e26480c2819301e405b800511ee030eab189cc817702ec36587d70bba3d243ca80e911de23c49968933033a14c4301403f807e0014070403f800a274406481ab01920f1c002803f00f2342c06183a10552254c1f485dd0a06135c1a4835709a6228c4e9887110b60adc1db81ed116624cc27383150a6e180a061c03f000a01e428184d70186228a064c005059a03244a983630a3503260028523000a00fc03c850311ae222201fc03f0236035201fc0c90746001416682a90dc238c46cd85a1007e01441bd837507d21d7c3a689190c4a079a08dc0c90356001408d84ab0a4604e403c8221072600144448ceb02ee0ef438a80e70fae04b44e983c306ae1eac6b7411b800a046c2918139900a001413588888237046c03c411fa88e441c0cb411b800a22242918a3b19d605dca4983bd01ce0e4c11081cf0fae16fc43f888301ca226442f82d1114a575415c82bb0d521b1c13a80b1016a052a064c00509ae032406ac9cf000a319a064c079000a032415483630dc208044e98097000a194c4e640c9810a030e43b889b000a148c1ca8221016e26f2042c5c1000a557429140838dae036c69e863e80f30014328406988f62f0a01ec8010491001601e800504c500f603480dd0de24a6c2fd93f52b5e06ac0bf846d079200143ef82cd0bfa00f41d0857b01061c5c03c895b0546089c1698157063621f43de84fd0b5e049c1658d190922051c65840798bf61f7c3c482cd191e31941db81ed09ce22e4452807904ed020e0028069035656bc01e83a101ba1bc494d85fb27ea05fc23683c90fbe0b3467387d7072e020c4ad82a3044e0b4c0ab831b10fa1ef427e85af024e0b2c68c8491028e32ba041c789059a318c60a8c8d03da139c0ba88b9118a229403cc21f04f2037c124403d80d203742fd93f5007a055cad781ab08da001416685fd0956) (ReplayFast.packedGroup 6 0x2408f808d095606bc15482a7016a0d5c0d88bff186e306ca49887f10b62ab45db8c45015a048c2c380830fd502d615482a7186e002408f808d095606bc1548c1b016a0d3461d40b581ce30ec15b822e8163039c1de839705ea053c24680b501620aec15c887f1106226445281d3047209d435e814a86eb02241b78514823f075c1ba81ab036a039c09082a9033a073c1d182cd0012176408f82a7012e022407f902e86eb0dd409082a90733073c0ce437582760484154813d072e075c0ce81c1816e5754a448f0a824305f40a3405b85fe438a025c359055218741b994f70ffe01bc1d0817d0362016c2c386090c1a0afc038804b02421d4c0e0877d0392075604b802a83830d641d0817d0b0e0afc2c2860d03620bec3e5809713161a2c9c1802a82431f043dd86a105f624bc04981212035012e1b980e10eaa012c3e082fa80e30bb4370931f0d42070202dc2a906b218740be83750ffe0d8c03780090dc20754038839900b61f321ccc4e5011a51c43a84395873254fa1c5c68d22c50c160ac94b106090e2605e86cb08f10e16939927b06224a321c1d271065a49b202bc44f00ad0e0634e805686fb114402b437b889a015a044c08900ad021e043805686df131402b43658986015a1aec4b900ad0d4e26d80568697112c02b43478892015a1a2c45500ad0d0e2b880568677111402b43398886015a196c44100ad0ca621f8056864710f402b431b8876015a18bc43900ad0c5621b8056862310d402b430f8866015a185c45900ad0c2622b805685a3114c02b407d86a601f2101c73f040502e61dc80b883b700c40ed429f8d0e22ea092c55902490a1632d940a832303e40c84225a64a498c06a41398cb609ea028c05126322372018c7a308da17dc11281390b0a270caa9829f0a561bc41ba83090ba6183c16880350f5e259499c87870f920a149ea8f350615004e0188012861703fc254916122be1f9423a8c3285a30c2c09c85f70b0a0c242e9860f0e3611b4168430b827217dc2c283090ba64dea184c52b08da06ca17fc44700ad0bce259858f095d0896112817c85e3519c27a89e2844b1e8c2c282f105e6270c34182252aa631d211bc2ff046e45041849168846f0c2c11b42ff9dc24552178c5f70b0a1e8c2369553044a0a7c1b983690562270c38d86ad05fe1f44178809722b10bfe34186a50f020bfa178c2f10f921a0c9f0430d8f3a23a213ec27d061a1c946c790e9020a44ba186d0eb22fe0414898427d84fa1ca43969181020a44ca01fc03f17e90be63c6806885cf1c9c02b42cb8aae157418e42c78b6216b42aa8557068d035606a8056851700048c4901908fe340a132c31306222622131c41b00ad023e0e3802d011e1a8c0354243891625fc0694217a61e46da0fec1450696051a0afc21700ad045e1648116805700ac02b413988da26ba02bc057058d01c637084e50805015e09c81af00ae309409c8c6d02be32cc270878900e211b464083190955057e5cb82cb18120b9c5568ca9001204e40af8caf09ca32c45db8f0b015a30fc37095170f9d057e4018cb080af015c658815f059630241738bb7015a00246548b971b4630fc4018caf097a0aa437080e082bf309402b835902720b2c60482e719622edc0568f0102560e7c0ba8009196632a45cb80710ba217cc27083c908da4fd43d08da3190218742558c3f048622bc2f484f3121a26ac132887f03fa1caa02bccb102be0b9c16580571811057e1658c0905ce057c0958f011961057e6128c810272173c1cf826305f232cc25584cf0de21e0c1ac85870fa6149429387cd05f60bf41f78009001e0b74186815f05150be609c87832665098e09c84e10be61e0c1ac85870f9e0d9c3e9800909ca098a173c871265a04e40d78c2505f211b438d82e709550be609c81af184a32cc5cb806d194d0bd642a95d485970b1c0d88138858f324c16382f905ea302409c871b19020f5c0d9929b0f120e3c1658b9718ae329c07585da85f30b2c62b82f502721c6c6408009172e32bc01a8cb10b0a06b41c884ab184a0bde1a7808485cf22bc64042cb85ce32cc09c877705950bd61738cb283030f440c089631ef2117a176c6e100d50b9e4038cb080e301c409c42e18b0e149a0b8c40f279605c46db42dd8b3a4cea16dc5f10fe50b4e847853720a10b463d18501044a1cf41ad87d0859732bc163c81119610afe80c91b6854b01ec448429d8a7204da14cc41317961042062d2890e661cc4949407d85820f0c062405780ae01f2114c5cd10b608a47808bb70d6e04ac056937f09310a1e03b8976846f0c4c89d403d807a0e1a114c98511320e6c3f687ad0471074e1cd81d30d8e08e2111c0791745085e10b8229044608dc86441f1852e07c414d4285a76a1f22140cba304f309e4408880b17f509f6396872921e109e65e9880317a909de38094c284db202c6a8426b9c42201c7114263a33e0812124c2492076454c105914a84930924818820d205d092610c8344848b0914924820b240d091610c821323a108de114843d21c108ae00191211c22420a114c2170446114c21d90ca8447115c22a83fe842f0b84765845908864b8a102c61b064d080e99c919e83df18b4a228c6a81670da4ab3402b83de1544059802a83eb02ec6a641ef8aa207bc2258433219507be85e843f258d07b62f98375044e)) (q (ReplayFast.packedGroup 6 0x7360a081b11832132c07480b70c6633aa0e0c1af028106f615181a78742344a0c5c807199505ee0bd818b21320c5c938418b86720c44849417ba4f2464c9368997212905ae1c28383062a0dec93c415d81122f92064c1cf0015024e04980c8829f0b143be82ac826705c42014117a0520b44815409d87963cdc79080df02a6045a01cc14f0072498a030c5070082193c0de8061013900e60a7816b001600e40d3409d823205ec48f891d26ea2194349842f080e1e44099809b013a52dc0ae8471059e0b640c583b90525069e0d38687274200447d390930caa0104a34907b07c2414c84e81bd0f7a428c0e087c32141070628283130cfe1d5c0e5897126ea50ac3578979080d069e34393a100223e9ca348057041648a201cc14f28d20f8401c816b09ea069c3de89150382472c3e18520838318ac1308869033a002c11a820b2465069e1f087bd0c56073201cc16b029e065432d8039068a07040d3804f279622340e6c7c317be04ea0e0d263029d00e601c814e834f06540d3888d0be2517c90541a783060a74912875080731fec01c416b829e1a1c35b8657005e06dc3749263032a124c0b54195832a0d1417f9092832b425c02b926e82d70594180829c82cb223416e85f1063a39520a7c14f02ca0ce4188909300be0f7c3a187bd214614cc0c18267095505960a7833900be0c44849865b001606f484e864f0f7a1f0c85190a10a6619f43ab8b5d213e1aa43f8850c829f017c84a87bd00ae49b40a784870011053e941805724da196c00581bd24fa193c3e192810eae1f945ae927f0cee1aa43f887250d5e267c0c3405f80be425c19c927680bf0c6c1a290948017039c8f2809720ca053c8f7805f23c2002c8ee94691075053e00591dd012e419407391e5041e473419c93cf23c1002e04b906501ce479418591e70f7a039c00591a3121647bc04b906523ca0c2c8f3805723be196c0a791e10d0e0d140018b5d14961f0c8f591e923da073433b86a90c961f943ab87f1170214320a7c09720ca039c19c91e48017002c8f3809720ca039c8f2833907c24782005c09720ca039c8f2869922b2086c00591dd23de109402f91e081e317c468140e7812e039c8ac80e723ce025c832833b28d24782073c0e7012e4192073c7c101e204848f680e723c20c5c8ef8959230e0b5c3e391dc81e303c4073832923c104a600893ca81cf52ac83280e70b0a1f1c04a883c81e3183400140e7a9560f6c8a280e700064194084813681cf060c34383db0e7a47ac8a2884128d247bc0e691cd05361fc41398128817b43b4984832925e902c62f6834309e6056413185431f5d028e214802a806b0dbc5d14007801202c409b8007054e00d40738bc527e61d0439d820309c20f24154809707ca0f9c0514035816204dc15482a701e206c49f984e104061d0405e81af006a025c07f80131082065205ecbbd17de2ebc09b80d917ce0d7405e803103b62e7c131912481e3001c0588bfa81cf039c05881370e7e4fcc0038ba681cf05ac00380b1026e0aa415380f1177e053c5f481af09ca03fc19b80e7012e00ac98783e7034d039e04b8bb9026e0924000930f0336039c06a85b51fa2210421583e70ad208dc5e6414f844204dc1ae845d02ca053a0cac02b261e069ca3e824881e302c409b8097054e0f9c1f293f30e821cec27083c905520024051c7070fbe174401a80f1014621041c3802b261e3644199950c82d702c45cd4007800e00220b2c6cb0b920e544638388800f02c409b81af171602c409b8007011a2e7a003c0b1054e0aa45c7816517de001c5de41658a5a2e345cf8165171e2e6c0d18b9282cb0e6c5cd8b8f04420f0c1e081770fb203b437e80b5083e4b040a98789056a0d5c1a0414f83622ec205ac221077654c40f940b18162022408f800909ca025c05a81af05520a9c07f903906de303466590631885052e0ac808b191e314c4728c3a821f00848a3816a8163047c0d782a7021d011e08f81b10162002408f84e5035e174415482a7008e4fcc1f286f10e761c1c0788c1b014630cc60f8c1d17fa372c26c93b881473f44051849a80fb0b0c3fb40478012047c023808d0955011e08f81af054e02c4154852d00fa34b46a88d411a4a346c03487890f1a011c698407d8162047c0d782a702ca01f40a58cee80fb059415382a9023e06bc296839f06b2053c8a381c100fa06520e0c16d004250ec308414f854e047c0d781650a5a053c0cac14b19da33cc67b82f919e10596154823d023d053e1cf8009023e13940d785d105520a9c1e182c1008e059406d849a82973c2c4388c1d185230d444f822121f1039e98793dd032a4dda05ac1b1023d02c615382a9023e06bc05880b5186606c46268c8f18ca305c0e78393016e1c6c17a8cea816b002408f81af011a02c415384ab18660c9463240b1823e06bc1cb80b5029e02c40d8814a816302d40a782210012047c04680b10956039c47280b9036230120a7c009023e06bc04684e5016205b405a84ab05520b340cd82a7029e314c0e7834d02b20f9c8d2414f823e06bc1538c1c8163047c0d782a701623074058811f03621c6c05a82a7029e1734aae8871265a319c0368c5a829f0a9c60040b1823e02d4004808d0956053c472822103621c6c4f38c19039e02c20a7c0b5023e06c41cb81af02972ff40e781c0816b) (q (ReplayFast.packedGroup 6 0x5fc01887df001200f411380470e36037407280f3271e1aec31486e3001e019c4a180f7051e03d4047807304ee3ef2047c3a513c21a9a039c00d0e3601cc333809f005606bc30688ec80e70024371825f07420d6c1484067807a1c6c018848f12fe3ef40a981af01e61e24072800f01ba4e3c00684ab1a0e17ec3ef80a300ce098c64b8cc91022332a033c1ad00e6327c044806680e701cc60a8c8d069e0e3c1d7821d07b231e446488b3030101ce408823100cf0e048654047804600f46838182807b066401e812d032e04dc07580672b5e05141038073008e0224acf4073827605f40a3839725361e24ad781450bb60542033c183007b002400685fb07aa05fc01885d10e3603740d6820724b61bc425587890f361e840d7890d007a123c0a9808f03da3dc499c956f09e201cc09284b70c1a019c3c1824b0fa60ac449c40a3972a2e8c4088ba480cf028c0338b95172608745c840a39942323c10e8c7a80cf028c053821d18aa019c64b40a7990a019c62940a398e23144033c0eb00cd023e004800d0bf6023a01ec0090e36081c00685fb007a023e27284731b6e048cae1887d0f2d00f601880dd00121c6c06f83d524b61e84006879b121a06bc3c484ab0de206b42e885fb02fe3dc499c956f09e201cc25b803d018e019e2f2826305e623f4481883111a62174454854700ce30546468c63193e0e3c1d794cc80cf20445ca8089022500f66508c8f182e332c63283af071e179413182f311fa240c41888d3115253342a3400d801a06740048c4d00ce312c0d78811187900361ea8031001a037492d803d050e10c4247403d807a0f54006925b0f3600c400484ab01ba023c27280a3090e12240d781ad174a305c66580a7016e098c32d911302ae0aba053cba5182e339c66580b704c6449c39691288147003404781af035a12dc01e83d524b61e6c06e871b014e003c0ab8c8f19422e9460b8c65199603ac05140a7801a002404784e5014d023e00680090ba2284c2b685fb0f9e06b401e83d524b61e24018808f095503260b7956e811f2e9466a8c1709e6368c66588710bca098c2a0403d801a00c400483d524b6037438d85d10bf6019c01e80e5271e003c064808f142606b43e781af10fa075420686691f7a03b424793fb04861fd41d583350f1e07bcaf740ed91ea250c8ac408f801a032401880dd001200f49c780e500ce0f5492d85d10bf605fc3ef80ed09121994204840d08fe19a47de85b70c1a04940d7848f11ea023c5ef40ed801a0f5492d803d01ca003c01880dd00124e3c03380a681930f5492d803d01ca003c01880dd00124e3c033866103aa029e0d7860d056605aa01ec71b035a002403383d524b61e843cd80dd0ba217ec0bf80310fbe1c6499c938f06f206bc359956f055e00f4039860d014e1a040b540a7806203749c783d524b61e6c255816f0f06029c13180c7992e204466440a7a5021f9493e408f88160ce40b040738ba21f3c0b7931e80cf0f5492d87a10f361ddc27281af05560f8a01ec17f075600f2006c17d028e060cad780dd1a0e051494d86f1032e1e24006402399d6019c63e8141004630d42fa80c9194600244088ce9011a36dc09181ad19be15b466b82591831019e0118c35011e0f3403381410bea032465180090ba20d546758073102233a42728db7034a2cc412880db0f761d2c035946b052a029a051c175016e24fc088858d106a0d7a047cc910192328c1a780c919462e9c675839119220ebc03380df07b2233c666885906de135408940678282008c61a85f50012019c6748db709ca2e9c666836f011e03ac63383d1035210ac04b8089218e098c0468cde811f0504004806719d213945d3809709aa40e2033c0c911d6328a011c023189e03246518199001233ac66685ed174e204467480670b7207ca033c0c90365008e004814100ce33a4064808d19be328c1d985e90046319c1c6808f18320c1464884e5044233ac3eb823302ee066466689a7094e05cc076887f11061bc41a4835110be229463e82b504ea08a40f5836906da0cfc3cf80db0a2210743a5408f974e00240a0806719d203240468cdf09ca008c6338ca3071a08cc04282ab00ea0d241a886f118fa1d4c28883a7029d019e011810318cd008e0648ca319d604fc0648ca3174e33ac1c682330766050400484e5011e02346668f7510fe4cb442d88c91e1636d42d586c918320d2463e8c91057a05a41d382c12bda008c0e380670c220ab415f943d1042028a047c009028203246518ba7104e30641c68233076633347ba932d119236d42d586c9069231f46488169074e0b04063808e827f2044674410383d23332064cceb199a03240e08c350bda319c0de8c4f028206c460c85cd174e040caae40c9837a313c6668141036230640048ceb0b9a070461a85ed174e0734aae80e919d221c427282a7265a068409f81c318fa066c06441bd82821cd410181d304b602b40a08ba7036230646758ccd0bda03a45db8871265a06840de813e8407080c66641d3999a074c101cc67038230d42f68375174d074e00486e119d21b8c36d86b702820e8466683c50546089c01781d30be20fac0d385850c3210544ec88670ac9074e66f81c1186a17a45d381d3099603a462782030546069c09f822f81122f8a101cba7038230d466f85e903e70dd463341d3974e) (ReplayFast.packedGroup 6 0x13942e8807f008e01b437082ed0cea01c44a58fa680db00140d8804700fe008c1e08009007a005c00381af09ca01b41e183571a260dac03a8341067e054c010810f202e02045c480d70a7101d627280db00d61a8c3dd813280db011c03f8023078200142558073002e06bc0d8807527fe022c0ac806d27ca30ea03ac0811712303c03a8c048103067c43f885b266a0ddc7858c45026230e2023c07f00460f04004803d000a12ac00b8007035e13940d8839f0c3a012c037835903860dcc0408047067a14bc99a887f0b9a04ac42d89850a160bec5db90190ed202b455887ec80ff008c1e08009007a00142558017000e06bc27281b10ba21f3c2c385a500fe012c03781c31b42011c16f852e80ff002401e8005095601cc1318023000e06bc27281b100fe2e440478b8d01061d4c28883a924c609fc0e7816d27fe469a041c03d000a002427280070956023c2c387cf035e06c437884cf17260f0c1ab8d1304fe020c1b5806b0fd61a8c087914700c6091a047c00910560d8c37884cf172501fe2c3800909ca1f3c074806d10fe220c42d883300fe0b9c04786f11055023e5ff8c03001213941b782e70de20ea4945407f8b4a00247808f0b05ce04ac37886fd07e220ac61b40798012001c27281b1182e2e94074806d10fe220c42d883304c60dbc17384ad0de2162c415955d189901ce0118009007a00140d784e503623314606807918862e6c0048ccb0b9a0e7461483c1000e2394aae8c5b10e221ec996898f0aa601cc1ab84170d421a8c04e4079801206bc614800709ca20ac37884cf034e321201ec00d007a019c02cc803199500f600281af007a01e402c8c4c80f308cc00281af007a019c0d880790956132c2f2807f099606c49f98c1718661bc405b861e807b019c401800c800b00140038182800b060c0488145011e06740968423000a065c01e81a3036a0f1c0d5861d027a06240a34005811e06741e2861d026e00140d5813d016e051c0ce81cf0016511c0ae4005800a06d2048c13b011e060c00381c3028e06741ab81cf0122051c0ce8009039e36fc005800728ca075a048c1550ede002ca6f94a3262a551c850821b252d023e09d8423025a060c003805103060e8400481411a26012c0a28147026e023c0cb85b9015e089c09e834927ce06340618154811f1bf40758e0f11fe0b9a002c137023e00f43f78423033210840028137023e0664210814502fa0c640a3407f8046019c4018c17189a30cc05b83c110c501f660b8cd5189a30cc2e3958080f300344018ba480cf0034442800d044606c460a8067186233245d1805900da312c43f80b710b62edc6734067835e088a02cc03700a31fbc0064037804622140d8805112b6019c9a983eb06ae00dc056805910062e946198ccb2b4e323a01bc2a3078a0e842a7803680cf0a8c1e28227074211f436c8027025e4d2c12e82eb2a0501460118091095201444018ba51866332c2f784cb08b501460118c631746332461885ef06e900a6254888e801b008c004800d007a174438d80672a9e0394079800f00521b8c37b80790b0e05241b384090eb206cc170835900a101e600485d100ce00a438d80e50dc61bdc03c81db0366183415183eb04b6025c0a6848902f501e60798a1303661efc4ad4029805206c403380f301ca003c00481db2a9e1ddc018871b02da174425580a300f2161c0a484090a4205ac170809703b213e414782890506063c0a1807f015501e603c807d102232346188cc900ea334a03ecc8f1866332c03a8cd480f331fc6118c97193201d607480b0805306cc004806701e6039400781db0052161c1b3840907ce05aa014c031005212ac25b871b00ea0d0c5ce8c2b188a330c6438c0f0bd2056407480b701c501d61eb80310956019c079878901ca003c38d807500f20d6409a40758c1a00a603380f30f120394007800903b61ddc2f9871b0ba200c450987cf0ada1efc3db807500520f5c2558079073e025c015930f00fa085a03cc08500f2249c6158c3304b2307a03cc3b902b201e2042cc05190e323c12c8c6880f33c84a12887f173a31146078fe519a900a60148c9b18fe308c2d48c98805320440144075991a30c466d85a919a500a66478c33005233742bf8cd480cf00c4255871b02da03fc25481db00ce06c403a913d04c62e6c6428c5b199630a464b839105ed01d600493ff00ea308c6198c2906de098c8b7881109ca30c203ac00902b231fc6428c8f10220dbc1318c8d09ca45ba033c067036501ce64281591851019e01884ab0e36019c9ff800903b612a407f84e10086092c0398c311852098c1c0917080e717a40ac8c8506ea314a033c1db095203fc01884ab0e3605b489e8263190a316c6148faf1106220445288b70f5206ca023c14b27fd010e27087a10be64fd4272800707c500f60068023006206d4211803d033a010c0cb813702760e6c023815102fa021403a959503f9011e0da8197026e04ec03c81770792047c30e8421028e15ac0a2404382760f4c1348031084606d409b804303ae01e435d861d084204b43878147028a03a47ec821f0171010e0188423036a05440be814701fa0514a928182807b008c006803d0802060a01ec031084606d401e83c9079e05440a280fd024100f60cb813700f203fc09681b906c6047cad9804302890036011800d07aa)))) (q (q (ReplayFast.packedGroup 6 0x25c49ba804080bb1f0c8ae405b80b604ec02e808080b70fec03c805a8103436402b896880c71cfc0318093055501ce0a2926280bb047c08d872e8037006c08d80088037006c00440459cee015c7fc401b80360234931401ba75e004400d926302961a1c18083e128d200641fd8169028a04ec07984e9001e12745d18281028202a406980a1066e200c009401980e60204a34817501ea49540df805d010e0a341089293203200644cd804502aa4674897842929ba1bfc9c788b10cda47248be818f01320c4c08c809b031103d60ba800900e603d405f9263275e00447d380f108fe04420bad469001201cc04092d9248a05d49318687011a1a920bac65d04164802007c14502960c342308241001e009207ad0051f86196c0db408180e642fc874865b0d0e020442484128103046c32d8e77017e498c9d7814b00224f2c0a480f108fe04ea039c081217e069c87182d121b239dc05f81ab0132074407a8691116201cc9d0801102e903d608d847f01e906ae0d390e305a2436434c80bf28d206ac0a5828b051906ae25594dd0a6e417a0d3c1290292406434c9469051902060d3808080e701cc90741a786161a640d381ab012a09520d5c30b0612069c98080bf02960a2c10c9218834f0c2405a81290292406410c80028253051c9d184290c4a04a2040c3090d32020405a92ce81bb037482241a3822602d44ac816b028a1f047d3901900420bf409083768197032c869830925d50686168834521dd067e19d83232089017e02f806e832b545c09d404b809606520cec19f033206720cfc19925250676394929883331c9439692948097066419c804a83334254196909a832f416482a834720b90276876809d218506569469099067649e208ac11524e64a3402b909a83230124088863a8093482c207804908221894424815e8247025c07bc0f7024603dc0c890bb061e43220c8c0f706520d2c962418fa4aa45f41399316831b125c5d14063804a018c0e2413f8bda04fa0c4c693111607da0c1c14b01b3167c09d40a581a6036405281828207052c09d403586ca00d2002c103000903ae075800482cb059400240f181e20012046c08d0009060e9ee800483031884002417d85da00120bdc2dd000905c60b8800482eb0a64002417385b600120b5c7cf000905a60ed800482c30814002406b80d600120aec4e100090566133800482af0fd40024155a66600120a9c403000905469a38004829f36dc002414b8be200120a4c5810009051e2c38004828b161400241438bea00120a0c1af000904f627280048277183c00241378c160012096c609000904ae3038004823f174c002411b8ba2001208ac11524e20df484c411586160dec84941138c0a0012088c88d000903a6074811121be0d1c877411186fa0d2c98540e9a5ba431418492d281970c8c19d90de818700144ac864d1f4d02e605480090b7202ba05ac60d000902c605c80b0806f00dc00240a983620012005c00b0ee6082410a907a80bf017c84c832924f101be84b92850616017c931928680d313d43fc89a2800b001409b404b861649ea002c1830012012c0da817f0256051409d8111023e00140d583c7027a01a41d080a9028e0adc1f48089012e0d2413781550b06030c2b18d5d032d01a602581b5027604440d5813d033a02dc2e6812d2aba21dc42c836f01120452025c051025a050409d880702a2060c05a806f032e001408f811b028a0024034819d00961b8424f836f129608040f380ca80d31bf407483c10fb205dc1cd806880df060c08f80090cea01bc0cd8112827f0dbc431413586160b4484b4133a1364a1c1a2928c82470d1418d82ff216d02d6091805103761dd409b84b7025a03a41174069844202d413280688263089c46182968227044c005412b83060444091c0070236005a090c1ad03560442089c399028d04460a8813b00a2201c01140ed8c6210a2072c0e501d9043e835820d2101043623f80530a263e9a081c5d110a103ae34186a529d6003c07540fda07e45ec02b916c8083010420340f781ee4b2c85c8339258503de07b8057062e4b8207bd0c706224352076c0ed259d03d62aa88b081e740f402b917881db4b9418b90d881d70c9c079933881cb03941878329217d0396964834b2199038e18f918a80e709ec289862500e6006c9d040df84960bc206ed0470646410a06bd1c5069646f205dc0bb21c5031e3e3830681770ca497740b9817609b40fa40b1821a34da057c885001902ae1358dce814f4bbc2849198814746ac82e820b235d02761a3837d21b90246982834b21d1023e1a3837d21b1022e045808f065a0cec871408fa19a0c2c977408ba1d24c4419c92f08107020487190bf06f643a2040c08125ae0c2c96c408186fa015c988407f80fe43348718311217d01fe03f92d706724b2203fc057062e4bba03cc34b068a4b5a03ad2b7216a0ca495740738c4e10242324047832a49c4942834b2131010e0c8875d0f9500f61a98b9a802f00f40048005008601cc0118009007a001400381af09ca06c4255801717fa30cc5c5839d0b9a011c60d8f0b10e221ec4c8898f00ea1d4c3788e0f18420d5c20b4075a4c601c6131836f012e01b604490c6808f00240d784e510560d8c33a804b0de2308460e81dd183d005e01e8005095601cc011801700f2001401e80070012) (q (ReplayFast.packedGroup 6 0x55441ec402180420d2c00180b5000a1f1c0a28015012e1efc074800d0fe24e3c8754021800600143e380b5028a005404b87bf01d200343f8938f260d005600287c7000602d40ea40038006051c00287c7016a013c04b87c50f7e0514006807f00f21fbc3f88079002a008480c84ab0a7e00cca8a801100460c24122927b12ae4bca011d0950e76008a019c015004212ac29f8009002e40643aa874b003600cca1c90cb0226043c08d807480670c2404480bd0fca2e92001c147000a1f1c05a809720321efc0a2800300fe01e42558015004214fc863821925c500ae0a181a8804300fc0194005816a00143dd87c100760514931800d0fde12ac0158c97172a098c1b792e925d61fc4973802119421f94972402b801a201c0a284ab000a05149318ccb00e22e92002c005012e00ac2158043028a001404b802b012a00240a38d9119f225140cd82bd1162404c0f24043800a025c0a2802b012a002401d81470366050c6c88cf9128a0aac1e886ff035100160048097000900ce0199056807f00fc8e08309237d00160278005025a044c05a8083028e40640a2800d0fde3644021874b00ea1d52021c04f000a04b40898083028a051ca8a805b0cc2014c021863116ea05bc368831c80871b5c021802c80eb0a24347871f1ae2189c0644005800a013e0a28044800b00ec0a28005095604840a38fa7009e256480c80c7050a1eec3e0812d016a01fc2b686a1001a01d4043808f0e8a022a03ac1ef010a1e3403a408f8d420f3404382c9077d022e0068005028e3e9c0278285016a00ec0d2853900e5021e24d833108c219e2010c683272900160a38fa7009e00444ac9019018e0a143dd87c1016a00ec00285ad00b64e9c01081b302a238c41b5836d05661d9c20e402184c214e45c68b95045a2e42002c0b5028e3e9c027812d0936008400889592032031c32d87bb022600ec0a281b3000a054471893a506d20db42a2873702de208c3a2867b03de12a48ab4083807650e203fc145025100ee0a280168043051401081471f4e00ea035d05b20aa0dec82e401f88c2118c0128427003d01460a4814b01bd00ee05a80148047008c3f8836121d60c8c8674033a0ba0c8c82c4015828a015c0ff80150716044c096814700a2406400480450076120c06d873b0066039c8ac8127065614743e5403b80ae00540a3804500124064035803b2b6a1e2a01dc05703fe006c0a3805120321f1419582e904561f945d2836f19950016002812f08210016097942901f654540024015828e015c00a951500fd005602b81ff028e10ac089812d00a2406400a804f00a60084412817f024201fc0418e550cc2120c01d85b70a3a04943e5408386aa0cac0418089010e08ac1248323020e40aa043d027218e041c81b408386ee0374071819f0612465a040c2b304a60ac203fc74b008900ee1bf83710b661f8c07c884300761a5c6b2832b0f95014602b81ff028e05144bf816d27960504255842b00a215d40118079047e1e344038c7e80f3032c98590ef06524bda039cba5100e2e5202dc4831ca9015e9f5842b005501060cb80d706fa0c248dd403f86520cec8e2401b80ae01cc00d803f01ca010402d8fa7009e0ca4894810b00a6466480c807900fe14b4041802101021f1c3dd91c3018615149ff408382420206063837680e7015c044803f00364b9403c807300ff0514255407980ae00fc00d807925ca0ce4980407980ae006c1a280ba80b700fc02b805b06520ce40a3930080e7098c5cd405b80ae006c01f92e5068a051c05d405780ae006c01f80e50082433486c831b0176256482481450f8e1eec25581a3013214fc82f40578012046c00d803f01ca010486690d9063602ec4ac8353028a051c3e387c10f7612ac80c8fa7215e0bf487980990a7e41cc02782d520be0cc424d8c7912fe11843508678808300fc00d8041219a436419190e880830104184832925e10106982833b25c900fe00d803f016a022a01fc01b007e02d403f403f816a00fc3da865b0d0a03e43de80bf0256010402b92b92626466c16b8009001a017409e801700ce0a2c40182fd18f5015e05f865b016a00fc34280f90256010402b801b0f6a1ef419c919925564bec16b80a700b60176004813d015d016e0958137002e0a2cae982fd18e500fe02b801b007e04ac0048137239644b47fc92ef013202fc09e847f0b6e016c0ac84f90956098c29f91c7104a45e40828ba317de200c4088bf102ba2f4202dd0192432016c2558567273e478c105925280b73e9c00a865b0a5a1b9427f403f80ae0ce400d805b00aa026401f8159095614dc8e180bf12be492c8c4813d00ba027c1ac80ae80bb083c955405b80ae0ce400d8099007e056425585372386482410582152496478c955403f8672196c2078fa7027a014c01f92fb0f864aac1079585249500fe053808916ba05845d1803f25f1015e02b90f1001204f4033800d0de6016202bc01b016a01fc68f808a808b005c0574041821a04e200dc01907f6006c04180b50036006404780908037498c0a5868706020f849d7801907f6006c039805b026e0104007874922b6015c84e400f89d2003c24e4041801201cc00c801b0d0e0c0402293af24c6052c02d813701120f8482f9469017e119c09e84810aaa02649f09089062619fc87190730caa017487981cb0a0a) (ReplayFast.packedGroup 6 0x4274400b8006001c3de804502f6052c4f18172800f002c04b805300c200ec003926300d9004e01d80168017002c00b801180e60032005c01300762e8c004801107ce002a009c03b00620a02008c0110296000c08d805d027500460a58003023604ec3e1815701520504009400b8296025c1ab835902360f74001813b028200c439084870022102427a805100d20674080800b0c3207c4013956e8017052c152800a802300c4001872100221ef47d38e79019900460018721033a4d4c9a881010f0e4f2c3e48011025e0b940f840138062014c25b8067001a003e01b8803199601f45d2400b8fa2057c02583e700b9001e2558263007900060008007015d00060038003012e0004029815f0d42014c0af80f70cb6007c01685a70296008a003c0170296000c0a78141006202a4033800d006e200c02c8ba5182e31346198089016e188a000c00b003a003c00980070002005a003d4691c6633e40038257049e00440b193a08003002ca34801d1c66004c67c800f003200040a380a9016a251424c804d01490006005801d002638cca348bab0002046c3e881f90f4d004e00783e7001e0074719800b002600440319469028208ec0144013801e0074719800b003651a41ee814102fa04c407f888f02d2004a00dc01d001e0d640f0400f803a002c00c800f28d238cc67c811b0006035402982b3049e093424e8461003622c43e8401b80061e9a007c01d1c66002c00c811b000605a406a802500a600cc0178035001e093c12680b9093a0a042308041109a090437687b904fa006c63c403583c61b9c0f0402f80060354029802500020b8c177802f05660452019ce3300060354029800128d24e8c37f938f0852128c00881fb0c4a0acc0f38703005f258c71881b2804b035402982b102290076005801928d2000c00e93251162537425580351aa6012429b837b0616431200ec00b28d2023404b801d1b220f9c057401d812e002c00c800f80060452005c01928d2046c93194ab0d0e0f840a58301003e195c32e801d00a6003c0018025001600e47cf40258cb2000c02980eb103e237c1f380d101024ed41e881b2803f0194352401d803200744e0803e803b52ac001804680330064931814b00d500669c4946900320074346938f112201c4008801f004a342401793cb0066046c24d938f0006060a019d38f27120154242803280ab1f7c0469350806751a4684938f0296046c2db854902f500be0a58409064213d407c8490804b19a480c8f290641007e4488011271e052c9c49469003e40641458bab01de266c0aa401f818211fc029889100224e3c9c494691a1203c49e5803126a1007600c938928d2007400f80b51aa6009445894dd0956012418582d3041a033c83c4025a8d24e246848d910912121c23f80530236052c46f80b307ce020477c836b060218941b880f10b6e4f2c1638d9106b626ac1d282271df2064c0a084a90491007e00e847f0032000480c866900aa027c0f2814712a20094348801f029603c403d8940803f005c37f805328d20ac404083d109123d7c0d9401d8032046c00e801f0cd2406479481470329007e9c494690236008400f94dd0856040a010c8b11082040a00fc22b0006354c0b9801e803b000c9c49469124608ac35b802f0926354c16883451ce6007402b86ff116200840198b9e80af0d149c482d11ce6059200ec2cb29b900669c48019090e01d480c814700ad006600e80190e9e0314033401f806612aa00cc01f27120fec00c946919f2014c4968075203201540f280ef13360cbc0a380e1030205542d286ff29ba223c0d48199031901d69c4946922b1007ea349389003d0076a349389003a007e3349158803b2244008801d271e052ca34938907ee4f2c00f81df1a0501c633081c880d7019473c405780ae04ca032c003029d018e0a0812e80c30dbc01e4057826a426418492848093354c051853721de4964105922080270cdc0098803031900f602b81850076016c001805300c2012401e814e80c3015c0c2803b00a600f40b5405b8006014c112812280af015c006818b192d015e0548c0c80a704f4004404f81aa06440af40438c621d1c186401b859a000c40f83e70082006c3e487ab06b501060d9835b034a059a00dc11d01d6046c001881f11be0f9c158822700620a040ab82cd029a025c296856704821a1c1809469053e270424e82a1003602b41d683d1016204fc00180ab0e4a09e405880fd011205dc825907520c243948608e7b00c100fe0018152807b005c0a181b28077023400440359aa601ac18580a2802b1d1435186a100c6169c00a4033868a0684168853720b9008611580210491008e0af86a30d42018c02f4021820e042408b40158d421d2406c8062800b00d401e8066800702d400287c50f7e1f1c1a48145009e1c840018015012a025c0748021007e12ac021804100460c241be82132485008e01d809d00660c4c0298e691cca008c86d4053868e397472c80232181010e215801480471fc40df87570ce21e4c4b8897b0d5e21ac02b80410046019437d81f6807f05149c7801480771924323809d06124b42019d083068e41fa010c145002a4e3c00287c70006008405a80970f7e03a496d87f10019008e3f881bf0eae14f429d83130f2625c44b986af12aa2684355861702b6061c13887e90fce))) (q (ReplayFast.packedGroup 3 0x6c07b801d0cb6014c00f816b00210076350801880370f849d780770055006600a81b300a6025c0018143029e013a00ac009002a002c0298003011a025c251805e802b048408f805300ca16942d3814b0006001c02d8097003200543e8802102bd0066001800700a618a4318863712c21d1424d8171295e05e42164011800e000c90583030fa5002e008814300150046004808d0006004c04b81b3007a014c032861300220aac1b7806e8017019400440078006001c0058019012e057a00cc05d0006002c003809707ce012a005c00b001203b4000400b812e052c0038003008600ec00084e9009d001e00389d70016) (q (ReplayFast.packedGroup 1 0x13a440f877b0001001600880030152005c004800d0062053c0a08005001e019a008c00b02960112005c013002a002c0298097000606cc0a183d10032) (ReplayFast.packedGroup 0 0x1001602ba000c007002200140b580530006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36793 : (runProg 6 (evenMask 217) (s36793,get4 s36793 0) p36793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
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
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h64 h72 h76 h80 h84 h100 h103 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,Z6648,(R u1 Z3 1)⟩,⟨(R Z984 u84 84),(R (R Z4076 u12 12) u76 76),Z7526,(R Z984 u84 84)⟩,⟨Z1734,(R (R Z4907 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u64 Z2452 64),(R Z5785 u100 100),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z141,Z3463,Z6809,Z141⟩,⟨Z1177,(R Z4216 u100 100),(R Z7657 u24 24),Z1177⟩,⟨Z1954,(R (R (R Z4992 u12 12) u76 76) u100 100),Z1954,Z1954⟩,⟨(R u49 Z2591 49),Z6020,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3686,(R Z6920 u24 24),(R (R Z351 u72 72) u103 103)⟩,⟨Z1359,(R Z4516 u100 100),Z7798,Z1359⟩,⟨Z2136,Z5133,Z2136,Z2136⟩,⟨Z2810,Z6218,Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3868,Z7163,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R Z4729 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2269,(R (R Z5543 u100 100) u103 103),Z2269,Z2269⟩,⟨(R u124 Z2987 124),(R Z6474 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3319,Z6696,(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R Z4098 u12 12) u76 76),Z7555,(R u29 Z1044 29)⟩,⟨Z1788,(R (R Z4925 u12 12) u76 76),Z1788,Z1788⟩,⟨(R u49 Z2502 49),(R (R Z5833 u103 103) u126 126),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3538,(R Z6826 u24 24),(R u65 Z221 65)⟩,⟨Z1200,Z4314,Z7690,Z1200⟩,⟨Z1980,(R (R (R Z5010 u12 12) u76 76) u126 126),Z1980,Z1980⟩,⟨(R u124 Z2659 124),Z6072,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3729,Z6986,(R u65 Z441 65)⟩,⟨Z1388,Z4550,Z1388,Z1388⟩,⟨Z2183,Z5230,Z2183,Z2183⟩,⟨Z2840,Z6350,Z2840,Z2840⟩⟩,⟨⟨(R Z748 u16 16),Z3889,Z7307,(R Z748 u16 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2316 109),Z5634,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3030 124),Z6512,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,(R Z6752 u24 24),(R u1 Z45 1)⟩,⟨(R Z1121 u24 24),(R (R Z4120 u12 12) u76 76),Z7585,(R Z1121 u24 24)⟩,⟨Z1826,(R (R Z4957 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2521 113),Z5960,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z270,Z3594,Z6844,Z270⟩,⟨(R u93 Z1281 93),Z4378,Z7725,(R u93 Z1281 93)⟩,⟨Z2035,(R (R Z5028 u12 12) u76 76),Z2035,Z2035⟩,⟨Z2748,(R Z6122 u24 24),Z2748,Z2748⟩⟩,⟨⟨Z502,Z3773,Z7066,Z502⟩,⟨Z1409,(R Z4614 u126 126),Z1409,Z1409⟩,⟨Z2210,(R (R Z5290 u103 103) u126 126),Z2210,Z2210⟩,⟨Z2876,(R Z6402 u24 24),Z2876,Z2876⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4010 u72 72) u100 100),Z7364,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1569 29),(R (R Z4816 u72 72) u100 100),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2333 45),(R Z5700 u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3092 124),Z6550,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3403,Z6775,(R u1 Z99 1)⟩,⟨Z1144,Z4171,(R Z7636 u24 24),Z1144⟩,⟨(R u109 Z1905 109),(R (R Z4974 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2554 113),Z5994,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z302,Z3641,Z6863,Z302⟩,⟨Z1330,(R Z4462 u126 126),Z7769,Z1330⟩,⟨Z2054,(R (R Z5047 u12 12) u76 76),Z2054,Z2054⟩,⟨Z2776,Z6158,Z2776,Z2776⟩⟩,⟨⟨(R Z537 u12 12),Z3839,(R Z7115 u24 24),(R Z537 u12 12)⟩,⟨(R u29 Z1474 29),Z4675,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2236,(R Z5472 u100 100),Z2236,Z2236⟩,⟨(R u113 Z2933 113),Z6436,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4046 u72 72),(R Z7503 u24 24),(R Z930 u84 84)⟩,⟨Z1643,(R (R Z4868 u72 72) u103 103),Z1643,Z1643⟩,⟨(R u45 Z2385 45),(R Z5760 u100 100),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6596,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3272 64),Z6660,(R u1 Z9 1)⟩,⟨(R u20 Z991 20),(R (R (R Z4083 u12 12) u76 76) u100 100),Z7534,(R u20 Z991 20)⟩,⟨Z1755,(R (R (R Z4911 u12 12) u76 76) u100 100),Z1755,Z1755⟩,⟨(R u80 Z2474 80),(R (R Z5794 u103 103) u126 126),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u20 Z160 20),Z3498,Z6813,(R u20 Z160 20)⟩,⟨Z1181,(R Z4224 u103 103),(R Z7662 u24 24),Z1181⟩,⟨Z1963,(R (R Z4996 u12 12) u76 76),Z1963,Z1963⟩,⟨(R u113 Z2605 113),Z6032,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z360,Z3691,(R Z6959 u24 24),Z360⟩,⟨Z1368,(R Z4523 u103 103),Z7805,Z1368⟩,⟨Z2152,Z5158,Z2152,Z2152⟩,⟨Z2817,Z6244,Z2817,Z2817⟩⟩,⟨⟨(R Z694 u16 16),Z3876,Z7207,(R Z694 u16 16)⟩,⟨Z1500,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1500,Z1500⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5564 u103 103) u126 126),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z2999,(R Z6482 u24 24),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z6724,(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R (R Z4103 u12 12) u76 76),(R Z7568 u24 24),(R u93 Z1076 93)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z4929 u12 12) u76 76) u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2508 113),Z5842,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3543,Z6831,(R u65 Z239 65)⟩,⟨Z1242,Z4334,Z7698,Z1242⟩,⟨Z1996,(R (R (R Z5014 u12 12) u76 76) u100 100),Z1996,Z1996⟩,⟨(R u49 Z2682 49),Z6080,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z3738,Z7004,Z455⟩,⟨Z1393,(R (R Z4583 u100 100) u126 126),Z1393,Z1393⟩,⟨Z2187,Z5236,Z2187,Z2187⟩,⟨(R u64 Z2845 64),Z6358,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z776,(R Z3979 u72 72),Z7312,Z776⟩,⟨(R u93 Z1534 93),(R (R Z4758 u72 72) u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2320 109),Z5643,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3034 124),Z6520,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,Z6759,(R u65 Z65 65)⟩,⟨Z1131,Z4134,Z7599,Z1131⟩,⟨Z1830,(R (R Z4961 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u49 Z2525 49),Z5968,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z283,Z3614,Z6849,Z283⟩,⟨(R u93 Z1293 93),(R Z4390 u103 103),Z7736,(R u93 Z1293 93)⟩,⟨Z2039,(R (R (R Z5032 u12 12) u76 76) u103 103),Z2039,Z2039⟩,⟨Z2753,Z6132,Z2753,Z2753⟩⟩,⟨⟨(R Z506 u76 76),Z3795,Z7087,(R Z506 u76 76)⟩,⟨Z1413,Z4620,Z1413,Z1413⟩,⟨Z2217,(R Z5305 u126 126),Z2217,Z2217⟩,⟨Z2885,Z6406,Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4016 u72 72),Z7383,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),(R (R Z4830 u72 72) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2337 45),(R Z5717 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6560,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3422,Z6796,(R u1 Z104 1)⟩,⟨Z1148,(R Z4184 u126 126),(R Z7640 u24 24),Z1148⟩,⟨Z1930,(R (R Z4979 u12 12) u76 76),Z1930,Z1930⟩,⟨(R u113 Z2558 113),Z5999,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z3647,Z6869,Z309⟩,⟨Z1343,Z4478,Z7773,Z1343⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z5053 u12 12) u76 76),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2783,Z6184,Z2783,Z2783⟩⟩,⟨⟨(R Z559 u76 76),Z3847,Z7126,(R Z559 u76 76)⟩,⟨(R u93 Z1484 93),Z4694,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2240,(R Z5483 u103 103),Z2240,Z2240⟩,⟨Z2946,(R Z6450 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z934,(R (R Z4050 u12 12) u76 76),(R Z7507 u24 24),Z934⟩,⟨(R Z1654 u128 128),(R Z4875 u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2395 45),(R (R Z5767 u100 100) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3171 64),Z6610,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3279 64),Z6676,(R u65 Z19 65)⟩,⟨(R u20 Z998 20),(R (R Z4088 u12 12) u76 76),Z7542,(R u20 Z998 20)⟩,⟨(R Z1760 u100 100),(R (R Z4915 u12 12) u76 76),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2490 49),(R Z5809 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3506,(R Z6818 u24 24),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1187,Z4236,(R Z7670 u24 24),Z1187⟩,⟨Z1968,(R (R Z5001 u12 12) u76 76),Z1968,Z1968⟩,⟨(R u113 Z2615 113),(R Z6054 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3715,(R Z6972 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1376,Z4535,Z7818,Z1376⟩,⟨Z2166,(R Z5176 u126 126),Z2166,Z2166⟩,⟨Z2828,Z6256,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z709 80),Z3880,Z7221,(R u80 Z709 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2305 45),(R Z5579 u126 126),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3020 u60 60),Z6494,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,Z6735,(R u1 Z36 1)⟩,⟨Z1091,(R (R Z4108 u12 12) u76 76),(R Z7572 u24 24),Z1091⟩,⟨(R Z1817 u103 103),(R (R Z4933 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2512 113),(R Z5864 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z250,Z3569,Z6835,Z250⟩,⟨(R (R Z1252 u72 72) u84 84),Z4351,Z7705,(R (R Z1252 u72 72) u84 84)⟩,⟨Z2001,(R (R (R (R Z5019 u12 12) u76 76) u100 100) u126 126),Z2001,Z2001⟩,⟨(R u113 Z2719 113),Z6092,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,Z3758,Z7023,Z478⟩,⟨Z1400,(R Z4589 u103 103),Z1400,Z1400⟩,⟨Z2193,(R Z5256 u126 126),Z2193,Z2193⟩,⟨(R u64 Z2854 64),Z6370,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 Z819 80),(R Z3994 u72 72),(R Z7332 u24 24),(R u80 Z819 80)⟩,⟨(R u29 Z1555 29),(R Z4767 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2324 109),Z5658,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3044,Z6535,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,Z6766,(R u65 Z69 65)⟩,⟨Z1135,Z4148,Z7612,Z1135⟩,⟨Z1834,(R (R Z4966 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2530 49),(R Z5982 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z3618,Z6853,Z293⟩,⟨Z1316,Z4407,Z7745,Z1316⟩,⟨Z2044,(R (R Z5037 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2757,Z6140,Z2757,Z2757⟩⟩,⟨⟨(R Z511 u76 76),Z3814,Z7099,(R Z511 u76 76)⟩,⟨(R u20 Z1424 20),(R Z4634 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2224,(R Z5312 u126 126),Z2224,Z2224⟩,⟨(R Z2890 u128 128),Z6416,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u20 Z895 20),(R Z4027 u72 72),Z7492,(R u20 Z895 20)⟩,⟨(R u93 Z1593 93),(R (R Z4851 u72 72) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z5743,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6574,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,Z6800,(R u65 Z118 65)⟩,⟨Z1166,Z4194,(R Z7645 u24 24),Z1166⟩,⟨Z1941,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1941,Z1941⟩,⟨(R u49 Z2577 49),Z6006,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z323,Z3672,Z6874,Z323⟩,⟨Z1348,Z4492,Z7782,Z1348⟩,⟨Z2083,Z5061,Z2083,Z2083⟩,⟨Z2787,Z6192,Z2787,Z2787⟩⟩,⟨⟨(R Z563 u76 76),Z3852,Z7139,(R Z563 u76 76)⟩,⟨(R u93 Z1488 93),(R Z4704 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2244,(R Z5501 u126 126),Z2244,Z2244⟩,⟨(R Z2967 u60 60),(R Z6458 u24 24),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u20 Z943 20),(R (R Z4056 u12 12) u76 76),Z7512,(R u20 Z943 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4882 u72 72) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),(R Z5773 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3216 64),Z6624,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R Z3286 u60 60) 64),Z6684,(R u65 Z23 65)⟩,⟨(R u20 Z1005 20),(R (R (R Z4092 u12 12) u76 76) u103 103),Z7547,(R u20 Z1005 20)⟩,⟨Z1765,(R (R Z4920 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u49 Z2496 49),(R Z5824 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z194,Z3528,(R Z6822 u24 24),Z194⟩,⟨Z1196,(R Z4246 u126 126),(R Z7678 u24 24),Z1196⟩,⟨Z1973,(R (R Z5005 u12 12) u76 76),Z1973,Z1973⟩,⟨Z2628,Z6062,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z408 1),Z3721,(R Z6976 u24 24),(R u1 Z408 1)⟩,⟨Z1383,Z4540,Z7835,Z1383⟩,⟨Z2177,Z5217,Z2177,Z2177⟩,⟨(R Z2836 u103 103),Z6274,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z724,Z3885,Z7260,Z724⟩,⟨(R u29 Z1508 29),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2312 45),(R Z5596 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3024 u60 60),Z6504,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3341,Z6740,(R u1 Z40 1)⟩,⟨(R Z1117 u24 24),(R (R (R Z4116 u12 12) u76 76) u126 126),Z7580,(R Z1117 u24 24)⟩,⟨Z1822,(R (R Z4953 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2516 113),Z5922,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z262,Z3577,Z6840,Z262⟩,⟨(R u29 Z1260 29),(R Z4362 u126 126),Z7713,(R u29 Z1260 29)⟩,⟨Z2031,(R (R Z5023 u12 12) u76 76),Z2031,Z2031⟩,⟨Z2736,Z6116,Z2736,Z2736⟩⟩,⟨⟨(R Z485 u12 12),Z3763,(R Z7056 u24 24),(R Z485 u12 12)⟩,⟨Z1404,Z4604,Z1404,Z1404⟩,⟨Z2204,Z5280,Z2204,Z2204⟩,⟨Z2869,Z6384,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4003 u72 72),(R Z7341 u24 24),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),(R (R Z4805 u72 72) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,(R Z5682 u103 103),Z2329,Z2329⟩,⟨(R u124 Z3082 124),Z6542,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3395,Z6771,(R u1 Z89 1)⟩,⟨Z1139,Z4156,Z7621,Z1139⟩,⟨Z1838,(R (R Z4970 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z5989,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3633,Z6858,(R Z297 u72 72)⟩,⟨Z1324,Z4426,Z7754,Z1324⟩,⟨Z2048,(R (R Z5042 u12 12) u76 76),Z2048,Z2048⟩,⟨Z2764,Z6150,Z2764,Z2764⟩⟩,⟨⟨Z531,Z3824,(R Z7110 u24 24),Z531⟩,⟨(R u124 Z1452 124),(R (R Z4643 u103 103) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2231,(R Z5452 u126 126),Z2231,Z2231⟩,⟨Z2916,Z6428,Z2916,Z2916⟩⟩,⟨⟨Z926,(R Z4036 u72 72),Z7496,Z926⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4863 u72 72) u100 100),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2364 109),(R Z5754 u100 100),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6582,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,Z6804,(R u65 Z128 65)⟩,⟨(R Z1171 u24 24),Z4207,(R Z7653 u24 24),(R Z1171 u24 24)⟩,⟨Z1948,(R (R Z4987 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u49 Z2587 49),Z6014,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3680,(R Z6889 u24 24),(R Z347 u72 72)⟩,⟨Z1355,(R Z4506 u126 126),Z7787,Z1355⟩,⟨(R u109 Z2116 109),Z5097,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2801,Z6210,Z2801,Z2801⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3856,Z7153,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1492 93),(R Z4715 u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z5524 u103 103),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R Z2972 u60 60),(R Z6466 u24 24),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z979,(R (R Z4068 u12 12) u76 76),Z7517,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4894 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),(R Z5779 u100 100),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3258 u128 128),Z6636,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3266 64),Z6654,(R u1 Z4 1)⟩,⟨(R Z985 u84 84),(R (R Z4078 u12 12) u76 76),Z7528,(R Z985 u84 84)⟩,⟨Z1735,(R (R Z4908 u12 12) u76 76),Z1735,Z1735⟩,⟨(R Z2457 u16 16),(R (R Z5788 u100 100) u126 126),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u20 Z147 20),Z3464,Z6810,(R u20 Z147 20)⟩,⟨Z1178,Z4218,(R Z7658 u24 24),Z1178⟩,⟨Z1956,(R (R Z4993 u12 12) u76 76),Z1956,Z1956⟩,⟨(R u113 Z2602 113),Z6022,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3688,(R Z6947 u24 24),(R Z352 u103 103)⟩,⟨Z1360,Z4518,Z7799,Z1360⟩,⟨Z2138,Z5143,Z2138,Z2138⟩,⟨Z2811,Z6220,Z2811,Z2811⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3873,Z7165,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R Z4730 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2271 124),(R Z5545 u100 100),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z2988 124),(R Z6476 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3320,Z6704,(R u65 Z28 65)⟩,⟨(R u29 Z1056 29),(R (R Z4099 u12 12) u76 76),Z7558,(R u29 Z1056 29)⟩,⟨Z1789,(R (R Z4926 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2505 49),(R Z5834 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3539,(R Z6827 u24 24),(R u65 Z226 65)⟩,⟨Z1229,Z4316,Z7692,Z1229⟩,⟨Z1983,(R (R Z5011 u12 12) u76 76),Z1983,Z1983⟩,⟨(R u124 Z2665 124),Z6074,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3730,Z6987,(R u65 Z446 65)⟩,⟨Z1389,(R Z4556 u100 100),Z1389,Z1389⟩,⟨Z2184,Z5231,Z2184,Z2184⟩,⟨Z2841,Z6352,Z2841,Z2841⟩⟩,⟨⟨Z750,(R (R (R Z3974 u12 12) u72 72) u76 76),(R Z7308 u24 24),Z750⟩,⟨(R u93 Z1529 93),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2317 109),(R Z5636 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3031 124),Z6514,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,Z6755,(R u65 Z62 65)⟩,⟨Z1122,Z4122,Z7589,Z1122⟩,⟨Z1827,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1827,Z1827⟩,⟨Z2522,Z5962,Z2522,Z2522⟩⟩,⟨⟨Z272,Z3595,Z6845,Z272⟩,⟨(R u93 Z1286 93),Z4379,Z7733,(R u93 Z1286 93)⟩,⟨Z2036,(R (R (R Z5029 u12 12) u76 76) u103 103),Z2036,Z2036⟩,⟨Z2749,(R Z6124 u24 24),Z2749,Z2749⟩⟩,⟨⟨Z503,Z3774,Z7082,Z503⟩,⟨Z1410,(R Z4615 u126 126),Z1410,Z1410⟩,⟨Z2211,(R Z5291 u103 103),Z2211,Z2211⟩,⟨Z2878,(R Z6403 u24 24),Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4011 u72 72) u100 100),Z7365,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z4824 u72 72) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),Z5701,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3093 124),Z6552,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3405,Z6793,(R u1 Z101 1)⟩,⟨Z1145,Z4174,(R Z7637 u24 24),Z1145⟩,⟨(R u109 Z1906 109),(R (R Z4975 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2555 113),Z5996,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z303,Z3642,Z6864,Z303⟩,⟨Z1335,Z4466,Z7770,Z1335⟩,⟨Z2056,(R (R (R Z5049 u12 12) u76 76) u126 126),Z2056,Z2056⟩,⟨Z2779,Z6160,Z2779,Z2779⟩⟩,⟨⟨Z555,Z3842,Z7120,Z555⟩,⟨(R u29 Z1476 29),Z4679,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2237,Z5474,Z2237,Z2237⟩,⟨(R u113 Z2934 113),Z6440,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4047 u72 72),(R Z7504 u24 24),(R Z931 u84 84)⟩,⟨(R u80 Z1644 80),(R Z4869 u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2386 45),(R (R Z5763 u100 100) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6604,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3273 64),Z6664,(R u1 Z15 1)⟩,⟨(R u20 Z992 20),(R (R (R Z4084 u12 12) u76 76) u100 100),Z7539,(R u20 Z992 20)⟩,⟨Z1756,(R (R Z4912 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u80 Z2476 80),(R Z5795 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R Z163 u12 12),Z3500,Z6814,(R Z163 u12 12)⟩,⟨Z1182,Z4231,(R Z7663 u24 24),Z1182⟩,⟨Z1964,(R (R Z4997 u12 12) u76 76),Z1964,Z1964⟩,⟨(R u113 Z2612 113),Z6036,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z366,Z3696,Z6960,Z366⟩,⟨Z1369,(R Z4524 u103 103),Z7806,Z1369⟩,⟨Z2156,(R Z5163 u126 126),Z2156,Z2156⟩,⟨Z2818,(R Z6246 u24 24),Z2818,Z2818⟩⟩,⟨⟨(R Z695 u16 16),Z3877,Z7209,(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),(R Z5565 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3011,(R Z6484 u24 24),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,Z6725,(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R (R Z4104 u12 12) u76 76),(R Z7569 u24 24),(R u93 Z1077 93)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z4930 u12 12) u76 76),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2509 113),Z5849,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3564,Z6832,Z244⟩,⟨(R (R Z1248 u72 72) u84 84),Z4336,Z7700,(R (R Z1248 u72 72) u84 84)⟩,⟨Z1998,(R (R (R Z5015 u12 12) u76 76) u100 100),Z1998,Z1998⟩,⟨(R u49 Z2693 49),Z6082,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z459,Z3739,Z7009,Z459⟩,⟨Z1394,(R (R Z4584 u100 100) u126 126),Z1394,Z1394⟩,⟨Z2188,Z5242,Z2188,Z2188⟩,⟨Z2846,Z6360,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z806 80),(R Z3982 u72 72),Z7314,(R u80 Z806 80)⟩,⟨(R Z1552 u126 126),(R (R Z4760 u72 72) u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2321 109),(R Z5645 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3035 124),Z6524,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,Z6760,(R u65 Z66 65)⟩,⟨Z1132,Z4138,Z7600,Z1132⟩,⟨Z1831,(R (R Z4962 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u49 Z2527 49),Z5974,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z290,Z3615,Z6850,Z290⟩,⟨Z1304,(R Z4392 u103 103),Z7741,Z1304⟩,⟨Z2040,(R (R (R (R Z5034 u12 12) u76 76) u103 103) u126 126),Z2040,Z2040⟩,⟨Z2754,Z6134,Z2754,Z2754⟩⟩,⟨⟨(R Z507 u76 76),Z3799,Z7089,(R Z507 u76 76)⟩,⟨Z1414,(R Z4627 u103 103),Z1414,Z1414⟩,⟨Z2220,Z5306,Z2220,Z2220⟩,⟨(R Z2887 u128 128),Z6408,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4018 u72 72) u103 103),Z7390,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R Z4837 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2338 45),Z5720,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6564,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3427,Z6797,(R u65 Z115 65)⟩,⟨Z1160,Z4186,(R Z7641 u24 24),Z1160⟩,⟨Z1936,(R (R Z4980 u12 12) u76 76),Z1936,Z1936⟩,⟨Z2574,Z6000,Z2574,Z2574⟩⟩,⟨⟨Z310,Z3649,Z6870,Z310⟩,⟨Z1344,(R Z4483 u103 103),Z7774,Z1344⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R (R Z5056 u12 12) u76 76) u126 126),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2784 u126 126),(R Z6186 u24 24),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z560 u76 76),Z3848,Z7129,(R Z560 u76 76)⟩,⟨(R u93 Z1485 93),Z4696,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2241,Z5490,Z2241,Z2241⟩,⟨Z2952,(R Z6452 u24 24),Z2952,Z2952⟩⟩,⟨⟨Z936,(R (R Z4051 u12 12) u76 76),(R Z7508 u24 24),Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4876 u72 72) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2396 45),(R Z5768 u100 100),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3176,Z6612,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3280 64),Z6678,(R u65 Z20 65)⟩,⟨(R u20 Z999 20),(R (R (R Z4089 u12 12) u76 76) u103 103),Z7543,(R u20 Z999 20)⟩,⟨(R Z1761 u100 100),(R (R Z4916 u12 12) u76 76),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2491 49),(R Z5816 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3512,(R Z6819 u24 24),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1192,Z4238,(R Z7673 u24 24),Z1192⟩,⟨Z1969,(R (R (R Z5002 u12 12) u76 76) u100 100),Z1969,Z1969⟩,⟨(R u113 Z2616 113),(R Z6056 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3716,(R Z6973 u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1380,Z4536,Z7824,Z1380⟩,⟨Z2171,Z5183,Z2171,Z2171⟩,⟨Z2831,Z6264,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z710 80),Z3881,(R Z7229 u24 24),(R u80 Z710 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),Z5580,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3021 u60 60),Z6496,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,(R Z6736 u24 24),(R u1 Z37 1)⟩,⟨Z1095,(R (R (R Z4113 u12 12) u76 76) u126 126),(R Z7573 u24 24),Z1095⟩,⟨Z1819,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2513 113),Z5865,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z258,Z3572,Z6836,Z258⟩,⟨(R (R Z1253 u72 72) u84 84),Z4352,Z7706,(R (R Z1253 u72 72) u84 84)⟩,⟨Z2002,(R (R (R Z5020 u12 12) u76 76) u100 100),Z2002,Z2002⟩,⟨(R u113 Z2720 113),Z6096,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3759,Z7027,(R Z481 u12 12)⟩,⟨Z1401,(R Z4590 u103 103),Z1401,Z1401⟩,⟨Z2197,Z5264,Z2197,Z2197⟩,⟨(R u64 Z2857 64),Z6372,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z3995 u72 72),(R Z7335 u24 24),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z4782 u72 72) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2325 109),(R Z5666 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3051,Z6536,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,(R Z6767 u24 24),(R u65 Z70 65)⟩,⟨Z1136,(R Z4151 u100 100),Z7613,Z1136⟩,⟨Z1835,(R (R Z4967 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u49 Z2531 49),(R Z5984 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3619,Z6854,(R Z294 u72 72)⟩,⟨Z1321,(R Z4414 u126 126),Z7746,Z1321⟩,⟨Z2045,(R (R Z5038 u12 12) u76 76),Z2045,Z2045⟩,⟨Z2758,Z6144,Z2758,Z2758⟩⟩,⟨⟨Z512,Z3818,Z7101,Z512⟩,⟨Z1440,(R Z4635 u103 103),Z1440,Z1440⟩,⟨Z2225,Z5426,Z2225,Z2225⟩,⟨(R Z2891 u128 128),Z6420,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u20 Z896 20),(R Z4030 u72 72),Z7493,(R u20 Z896 20)⟩,⟨(R u93 Z1594 93),(R (R Z4857 u72 72) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2359 109),(R Z5745 u126 126),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6576,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3452,Z6801,(R u65 Z125 65)⟩,⟨Z1167,Z4198,(R Z7646 u24 24),Z1167⟩,⟨Z1943,(R (R Z4984 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u49 Z2578 49),Z6008,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z325,Z3675,Z6875,Z325⟩,⟨Z1349,Z4494,Z7783,Z1349⟩,⟨(R u45 Z2084 45),(R Z5065 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2795,Z6200,Z2795,Z2795⟩⟩,⟨⟨Z564,Z3853,Z7145,Z564⟩,⟨(R u93 Z1489 93),Z4706,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2247,Z5502,Z2247,Z2247⟩,⟨(R Z2968 u60 60),(R Z6460 u24 24),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z953,(R (R Z4062 u12 12) u76 76),Z7514,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4885 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2411 109),(R Z5774 u100 100),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3228,Z6630,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R Z3289 u60 60) 64),Z6690,(R u65 Z24 65)⟩,⟨(R u20 Z1009 20),(R (R Z4094 u12 12) u76 76),Z7549,(R u20 Z1009 20)⟩,⟨Z1770,(R (R Z4922 u12 12) u76 76),Z1770,Z1770⟩,⟨(R u49 Z2498 49),(R Z5828 u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3531,(R Z6823 u24 24),(R u1 Z195 1)⟩,⟨Z1197,(R Z4247 u126 126),(R Z7680 u24 24),Z1197⟩,⟨Z1974,(R (R Z5006 u12 12) u76 76),Z1974,Z1974⟩,⟨(R u20 Z2644 20),Z6064,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z429,Z3724,(R Z6977 u24 24),Z429⟩,⟨Z1384,(R Z4546 u126 126),Z7844,Z1384⟩,⟨Z2178,(R Z5220 u126 126),Z2178,Z2178⟩,⟨(R Z2837 u103 103),Z6276,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z745 u16 16),Z3886,Z7273,(R Z745 u16 16)⟩,⟨(R u29 Z1509 29),(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2313 109),Z5603,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3026 124),Z6506,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,Z6742,(R u1 Z41 1)⟩,⟨(R Z1118 u24 24),(R (R Z4117 u12 12) u76 76),Z7581,(R Z1118 u24 24)⟩,⟨Z1823,(R (R Z4954 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2517 113),Z5954,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z263,Z3589,Z6841,Z263⟩,⟨(R u29 Z1261 29),(R Z4364 u126 126),Z7715,(R u29 Z1261 29)⟩,⟨Z2032,(R (R Z5024 u12 12) u76 76),Z2032,Z2032⟩,⟨Z2742,Z6117,Z2742,Z2742⟩⟩,⟨⟨Z491,Z3765,Z7057,Z491⟩,⟨Z1406,Z4606,Z1406,Z1406⟩,⟨Z2205,(R Z5286 u103 103),Z2205,Z2205⟩,⟨Z2870,Z6386,Z2870,Z2870⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4006 u72 72),Z7354,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),(R Z4809 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),Z5694,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3086 124),Z6544,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3397,Z6772,(R u1 Z90 1)⟩,⟨Z1140,(R Z4158 u103 103),Z7625,Z1140⟩,⟨Z1871,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1871,Z1871⟩,⟨(R u113 Z2551 113),Z5990,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z3635,Z6859,Z298⟩,⟨Z1327,Z4449,Z7755,Z1327⟩,⟨Z2049,(R (R Z5043 u12 12) u76 76),Z2049,Z2049⟩,⟨Z2770,Z6152,Z2770,Z2770⟩⟩,⟨⟨(R Z533 u12 12),Z3826,(R Z7111 u24 24),(R Z533 u12 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4647 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2232,Z5459,Z2232,Z2232⟩,⟨(R u113 Z2921 113),Z6430,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z927,(R (R Z4042 u72 72) u126 126),Z7498,Z927⟩,⟨Z1637,(R (R Z4864 u72 72) u100 100),Z1637,Z1637⟩,⟨Z2382,(R Z5756 u100 100),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6584,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,(R Z6806 u24 24),(R u65 Z129 65)⟩,⟨(R Z1172 u24 24),Z4210,(R Z7654 u24 24),(R Z1172 u24 24)⟩,⟨Z1949,(R (R (R Z4989 u12 12) u76 76) u126 126),Z1949,Z1949⟩,⟨(R u49 Z2588 49),Z6015,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3682,Z6890,(R (R Z348 u72 72) u103 103)⟩,⟨Z1356,(R Z4507 u126 126),Z7788,Z1356⟩,⟨(R u109 Z2121 109),(R Z5100 u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2803,Z6212,Z2803,Z2803⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3857,Z7154,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),(R Z4716 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5526,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z2975 124),(R Z6468 u24 24),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z980,(R (R Z4070 u12 12) u76 76),Z7519,Z980⟩,⟨Z1712,(R (R Z4903 u72 72) u126 126),Z1712,Z1712⟩,⟨(R u109 Z2424 109),(R (R Z5781 u100 100) u126 126),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3259 u128 128),Z6638,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3267 64),Z6656,(R u1 Z5 1)⟩,⟨(R Z986 u84 84),(R (R Z4079 u12 12) u76 76),Z7531,(R Z986 u84 84)⟩,⟨Z1736,(R (R Z4909 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u80 Z2468 80),(R Z5791 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u20 Z153 20),Z3465,Z6811,(R u20 Z153 20)⟩,⟨Z1179,(R Z4222 u103 103),(R Z7660 u24 24),Z1179⟩,⟨Z1957,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1957,Z1957⟩,⟨(R u113 Z2603 113),Z6024,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z3689,Z6951,Z354⟩,⟨Z1362,Z4520,Z7803,Z1362⟩,⟨Z2150,(R Z5150 u100 100),Z2150,Z2150⟩,⟨Z2812,Z6224,Z2812,Z2812⟩⟩,⟨⟨Z671,Z3874,Z7177,Z671⟩,⟨(R u93 Z1498 93),(R Z4731 u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 Z2274 124),(R Z5561 u103 103),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2992,(R Z6478 u24 24),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3321,(R Z6719 u24 24),(R u65 Z29 65)⟩,⟨Z1065,(R (R Z4101 u12 12) u76 76),Z7559,Z1065⟩,⟨Z1791,(R (R (R Z4927 u12 12) u76 76) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2506 113),Z5839,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3540,Z6829,(R u65 Z227 65)⟩,⟨Z1231,Z4318,Z7694,Z1231⟩,⟨Z1984,(R (R (R Z5012 u12 12) u76 76) u100 100),Z1984,Z1984⟩,⟨(R (R Z2677 u84 84) u100 100),Z6076,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z447 65),Z3733,Z7001,(R u65 Z447 65)⟩,⟨Z1390,(R (R Z4559 u100 100) u103 103),Z1390,Z1390⟩,⟨Z2185,(R Z5233 u126 126),Z2185,Z2185⟩,⟨(R u64 Z2842 64),(R Z6354 u24 24),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z3975 u12 12) u72 72) u76 76),Z7309,(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),(R (R (R (R Z4749 u12 12) u72 72) u76 76) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2318 109),Z5637,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3032 124),Z6516,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3361,Z6756,(R u65 Z63 65)⟩,⟨Z1124,Z4123,Z7592,Z1124⟩,⟨Z1828,(R (R Z4959 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u49 Z2523 49),Z5964,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z3596,Z6846,Z281⟩,⟨(R u93 Z1287 93),(R Z4383 u100 100),Z7734,(R u93 Z1287 93)⟩,⟨Z2037,(R (R (R Z5030 u12 12) u76 76) u103 103),Z2037,Z2037⟩,⟨Z2750,Z6126,Z2750,Z2750⟩⟩,⟨⟨Z504,Z3793,(R Z7083 u24 24),Z504⟩,⟨Z1411,(R Z4616 u126 126),Z1411,Z1411⟩,⟨Z2212,(R Z5296 u126 126),Z2212,Z2212⟩,⟨Z2879,(R Z6404 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4012 u72 72) u100 100),Z7371,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),(R Z4825 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2335 45),(R Z5707 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3094 124),Z6554,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3413,(R Z6794 u24 24),(R u1 Z102 1)⟩,⟨Z1146,(R Z4182 u126 126),(R Z7638 u24 24),Z1146⟩,⟨(R Z1920 u103 103),(R (R (R Z4977 u12 12) u76 76) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2556 113),Z5997,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z306,Z3644,Z6865,Z306⟩,⟨Z1336,Z4470,Z7771,Z1336⟩,⟨Z2070,(R (R Z5050 u12 12) u76 76),Z2070,Z2070⟩,⟨(R Z2781 u126 126),Z6172,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z556,Z3843,Z7122,Z556⟩,⟨(R u29 Z1477 29),(R Z4687 u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2238,Z5476,Z2238,Z2238⟩,⟨(R u113 Z2939 113),Z6444,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4048 u72 72),(R Z7505 u24 24),(R Z932 u84 84)⟩,⟨(R u80 Z1646 80),(R Z4872 u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2393 45),(R (R Z5764 u100 100) u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3169 64),Z6606,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3274 64),Z6668,(R u1 Z16 1)⟩,⟨(R u20 Z993 20),(R (R Z4086 u12 12) u76 76),Z7540,(R u20 Z993 20)⟩,⟨Z1757,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1757,Z1757⟩,⟨(R u80 Z2479 80),(R Z5800 u126 126),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3503,Z6815,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1183,Z4234,(R Z7667 u24 24),Z1183⟩,⟨Z1966,(R (R Z4998 u12 12) u76 76),Z1966,Z1966⟩,⟨(R u113 Z2613 113),Z6048,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3707,Z6966,(R (R Z374 u16 16) u24 24)⟩,⟨Z1370,Z4530,Z7809,Z1370⟩,⟨Z2157,(R Z5167 u103 103),Z2157,Z2157⟩,⟨Z2820,(R Z6248 u24 24),Z2820,Z2820⟩⟩,⟨⟨Z696,Z3878,(R Z7215 u24 24),Z696⟩,⟨(R u29 Z1502 29),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2300 45),(R Z5570 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3018,(R Z6486 u24 24),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,Z6726,(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R (R Z4106 u12 12) u76 76),(R Z7570 u24 24),(R u93 Z1082 93)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z4931 u12 12) u76 76),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2510 113),(R Z5852 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3566,Z6833,Z247⟩,⟨(R (R Z1250 u72 72) u84 84),Z4349,Z7702,(R (R Z1250 u72 72) u84 84)⟩,⟨Z1999,(R (R (R Z5016 u12 12) u76 76) u100 100),Z1999,Z1999⟩,⟨(R u113 Z2708 113),Z6084,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z465,Z3741,Z7017,Z465⟩,⟨Z1395,(R Z4587 u100 100),Z1395,Z1395⟩,⟨Z2189,(R Z5245 u126 126),Z2189,Z2189⟩,⟨(R u64 Z2851 64),Z6362,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z807 80),(R Z3983 u72 72),(R Z7320 u24 24),(R u80 Z807 80)⟩,⟨Z1553,(R Z4764 u72 72),Z1553,Z1553⟩,⟨(R u109 Z2322 109),Z5646,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,Z6528,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,Z6761,(R u65 Z67 65)⟩,⟨Z1133,Z4146,Z7605,Z1133⟩,⟨Z1832,(R (R (R Z4964 u12 12) u76 76) u126 126),Z1832,Z1832⟩,⟨(R u49 Z2528 49),Z5978,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z291,Z3616,Z6851,Z291⟩,⟨Z1307,Z4399,Z7742,Z1307⟩,⟨Z2041,(R (R (R Z5035 u12 12) u76 76) u103 103),Z2041,Z2041⟩,⟨Z2755,Z6136,Z2755,Z2755⟩⟩,⟨⟨(R Z508 u76 76),Z3811,(R Z7095 u24 24),(R Z508 u76 76)⟩,⟨(R u20 Z1415 20),(R Z4630 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2222,(R Z5308 u126 126),Z2222,Z2222⟩,⟨(R Z2888 u128 128),Z6412,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z883,(R (R Z4019 u72 72) u103 103),(R Z7489 u24 24),Z883⟩,⟨(R u93 Z1591 93),(R Z4848 u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2339 45),(R Z5727 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6570,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3428,Z6798,(R u65 Z116 65)⟩,⟨Z1161,Z4187,(R Z7643 u24 24),Z1161⟩,⟨Z1937,(R (R (R Z4981 u12 12) u76 76) u100 100),Z1937,Z1937⟩,⟨Z2575,Z6002,Z2575,Z2575⟩⟩,⟨⟨Z320,Z3651,Z6871,Z320⟩,⟨Z1345,Z4490,Z7776,Z1345⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5059,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R Z2785 u126 126),(R Z6188 u24 24),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z561 u76 76),Z3849,Z7133,(R Z561 u76 76)⟩,⟨(R u93 Z1486 93),(R Z4702 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2242,(R Z5492 u126 126),Z2242,Z2242⟩,⟨Z2963,(R Z6454 u24 24),Z2963,Z2963⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4054 u12 12) u76 76),(R Z7509 u24 24),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4879 u72 72) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2397 45),(R Z5770 u100 100),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3183,Z6616,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3284 64),Z6680,(R u65 Z21 65)⟩,⟨(R u20 Z1003 20),(R (R (R Z4090 u12 12) u76 76) u103 103),Z7544,(R u20 Z1003 20)⟩,⟨(R Z1762 u100 100),(R (R Z4917 u12 12) u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2492 49),(R (R Z5821 u103 103) u126 126),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z3521,(R Z6820 u24 24),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1193,Z4239,(R Z7674 u24 24),Z1193⟩,⟨Z1971,(R (R Z5003 u12 12) u76 76),Z1971,Z1971⟩,⟨(R u113 Z2617 113),Z6058,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3718,(R Z6974 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1381,Z4538,Z7825,Z1381⟩,⟨Z2175,(R Z5185 u126 126),Z2175,Z2175⟩,⟨(R Z2834 u103 103),Z6268,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 Z711 80),Z3883,Z7246,(R u80 Z711 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2307 45),Z5589,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3022 u60 60),Z6500,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,Z6737,(R u1 Z38 1)⟩,⟨Z1114,(R (R (R Z4114 u12 12) u76 76) u126 126),(R Z7575 u24 24),Z1114⟩,⟨Z1820,(R (R Z4936 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2514 113),(R Z5868 u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z259,Z3574,Z6837,Z259⟩,⟨Z1254,Z4354,Z7707,Z1254⟩,⟨Z2003,(R (R (R Z5021 u12 12) u76 76) u103 103),Z2003,Z2003⟩,⟨Z2731,Z6106,Z2731,Z2731⟩⟩,⟨⟨(R Z482 u12 12),Z3761,Z7029,(R Z482 u12 12)⟩,⟨Z1402,(R Z4592 u103 103),Z1402,Z1402⟩,⟨Z2198,(R Z5266 u126 126),Z2198,Z2198⟩,⟨(R Z2863 u24 24),Z6378,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z3998 u72 72),(R Z7338 u24 24),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1557 29),(R Z4783 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2326 109),(R (R Z5670 u100 100) u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3080 124),Z6538,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3392,Z6769,(R u65 Z71 65)⟩,⟨Z1137,Z4154,Z7618,Z1137⟩,⟨Z1836,(R (R Z4968 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u49 Z2532 49),Z5986,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3620,Z6856,(R Z295 u72 72)⟩,⟨Z1322,(R Z4415 u126 126),Z7748,Z1322⟩,⟨Z2046,(R (R (R Z5040 u12 12) u76 76) u126 126),Z2046,Z2046⟩,⟨Z2760,Z6146,Z2760,Z2760⟩⟩,⟨⟨Z525,Z3821,Z7105,Z525⟩,⟨(R u124 Z1443 124),(R Z4636 u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2229,Z5438,Z2229,Z2229⟩,⟨(R Z2892 u128 128),Z6424,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z900,(R Z4031 u72 72),Z7494,Z900⟩,⟨(R u93 Z1595 93),(R Z4858 u72 72),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2360 109),Z5746,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3105,Z6579,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,Z6802,(R u65 Z126 65)⟩,⟨(R Z1169 u24 24),Z4199,(R Z7647 u24 24),(R Z1169 u24 24)⟩,⟨Z1946,(R (R Z4985 u12 12) u76 76),Z1946,Z1946⟩,⟨(R u49 Z2579 49),Z6010,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,Z3677,Z6876,Z340⟩,⟨Z1353,Z4495,Z7784,Z1353⟩,⟨(R u109 Z2110 109),Z5068,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2796,Z6204,Z2796,Z2796⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3854,Z7147,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z4708,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2253,(R Z5508 u126 126),Z2253,Z2253⟩,⟨(R Z2969 u60 60),(R Z6462 u24 24),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z954,(R (R Z4066 u12 12) u76 76),Z7515,Z954⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4888 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2412 109),(R (R Z5777 u100 100) u126 126),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3229,Z6632,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z6692,(R u65 Z25 65)⟩,⟨(R (R u20 Z1014 20) u24 24),(R (R Z4095 u12 12) u76 76),Z7552,(R (R u20 Z1014 20) u24 24)⟩,⟨Z1782,(R (R Z4923 u12 12) u76 76),Z1782,Z1782⟩,⟨(R u49 Z2499 49),(R (R Z5830 u103 103) u126 126),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3533,(R Z6824 u24 24),(R u1 Z206 1)⟩,⟨Z1198,Z4250,Z7688,Z1198⟩,⟨Z1975,(R (R Z5007 u12 12) u76 76),Z1975,Z1975⟩,⟨(R u20 Z2647 20),Z6068,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u65 Z434 65),Z3725,(R Z6979 u24 24),(R u65 Z434 65)⟩,⟨Z1385,(R Z4547 u126 126),Z7846,Z1385⟩,⟨Z2180,(R Z5225 u100 100),Z2180,Z2180⟩,⟨(R Z2838 u103 103),Z6280,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z746 u16 16),Z3887,Z7278,(R Z746 u16 16)⟩,⟨(R u29 Z1510 29),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2314 109),(R (R Z5609 u100 100) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3028 124),Z6508,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3352,Z6743,(R u1 Z42 1)⟩,⟨(R Z1119 u24 24),(R (R Z4118 u12 12) u76 76),Z7582,(R Z1119 u24 24)⟩,⟨Z1824,(R (R Z4955 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2518 113),Z5956,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z267,Z3591,Z6842,Z267⟩,⟨(R u29 Z1266 29),Z4366,Z7718,(R u29 Z1266 29)⟩,⟨Z2033,(R (R Z5025 u12 12) u76 76),Z2033,Z2033⟩,⟨Z2743,Z6118,Z2743,Z2743⟩⟩,⟨⟨Z492,Z3767,Z7059,Z492⟩,⟨Z1407,Z4607,Z1407,Z1407⟩,⟨Z2208,(R Z5287 u103 103),Z2208,Z2208⟩,⟨Z2872,Z6388,Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4008 u72 72),Z7356,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z4811 u72 72) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),Z5697,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3087 124),Z6546,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3399,Z6773,(R u1 Z91 1)⟩,⟨Z1142,(R Z4159 u103 103),(R Z7633 u24 24),Z1142⟩,⟨(R u45 Z1873 45),(R (R Z4972 u12 12) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2552 113),Z5991,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3637,Z6860,(R Z299 u72 72)⟩,⟨Z1328,Z4450,Z7757,Z1328⟩,⟨Z2050,(R (R (R Z5045 u12 12) u76 76) u126 126),Z2050,Z2050⟩,⟨Z2772,Z6154,Z2772,Z2772⟩⟩,⟨⟨(R Z534 u12 12),Z3829,(R Z7112 u24 24),(R Z534 u12 12)⟩,⟨(R u29 Z1470 29),Z4652,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2233,(R Z5466 u100 100),Z2233,Z2233⟩,⟨(R u113 Z2927 113),Z6432,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z928,(R (R Z4043 u72 72) u126 126),(R Z7501 u24 24),Z928⟩,⟨(R u80 Z1638 80),(R (R (R Z4866 u72 72) u100 100) u126 126),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2383 45),(R Z5757 u100 100),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6588,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,Z6807,(R u65 Z130 65)⟩,⟨(R Z1173 u24 24),Z4211,(R Z7655 u24 24),(R Z1173 u24 24)⟩,⟨Z1950,(R (R Z4990 u12 12) u76 76),Z1950,Z1950⟩,⟨(R u49 Z2589 49),Z6016,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3683,Z6893,(R (R Z349 u72 72) u103 103)⟩,⟨Z1357,Z4510,Z7789,Z1357⟩,⟨(R u109 Z2122 109),Z5110,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2807,Z6214,Z2807,Z2807⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3861,Z7158,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z4718,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5527,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 Z2976 124),(R Z6470 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z981,(R (R Z4074 u12 12) u76 76),Z7522,Z981⟩,⟨Z1723,(R (R Z4904 u12 12) u76 76),Z1723,Z1723⟩,⟨Z2435,(R Z5782 u100 100),Z2435,Z2435⟩,⟨(R Z3260 u128 128),Z6640,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3268 64),Z6658,(R u1 Z6 1)⟩,⟨Z988,(R (R Z4080 u12 12) u76 76),Z7533,Z988⟩,⟨Z1737,(R (R Z4910 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u80 Z2470 80),(R Z5792 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u20 Z157 20),Z3467,Z6812,(R u20 Z157 20)⟩,⟨Z1180,(R Z4223 u103 103),(R Z7661 u24 24),Z1180⟩,⟨Z1962,(R (R Z4995 u12 12) u76 76),Z1962,Z1962⟩,⟨(R u113 Z2604 113),Z6030,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z3690,Z6954,Z357⟩,⟨Z1363,(R Z4522 u103 103),Z7804,Z1363⟩,⟨Z2151,(R Z5157 u103 103),Z2151,Z2151⟩,⟨Z2815,Z6228,Z2815,Z2815⟩⟩,⟨⟨(R Z693 u16 16),Z3875,(R Z7203 u24 24),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),(R Z4732 u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 Z2280 124),(R Z5562 u103 103),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z2997 u126 126),(R Z6480 u24 24),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,Z6722,(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R (R Z4102 u12 12) u76 76),(R Z7567 u24 24),(R u93 Z1070 93)⟩,⟨Z1811,(R (R Z4928 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2507 113),(R Z5841 u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3542,Z6830,(R u65 Z233 65)⟩,⟨Z1236,Z4326,Z7697,Z1236⟩,⟨Z1987,(R (R (R (R Z5013 u12 12) u76 76) u100 100) u103 103),Z1987,Z1987⟩,⟨Z2681,Z6078,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z452 65),Z3735,Z7003,(R u65 Z452 65)⟩,⟨Z1391,(R (R Z4560 u100 100) u103 103),Z1391,Z1391⟩,⟨Z2186,Z5234,Z2186,Z2186⟩,⟨Z2843,(R Z6356 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z3976 u12 12) u72 72) u76 76),Z7311,(R u80 Z757 80)⟩,⟨(R u93 Z1532 93),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2319 109),(R Z5641 u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3033 124),Z6518,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,Z6758,(R u65 Z64 65)⟩,⟨Z1128,Z4130,Z7597,Z1128⟩,⟨Z1829,(R (R Z4960 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u49 Z2524 49),Z5966,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z282,Z3613,Z6848,Z282⟩,⟨(R u93 Z1292 93),Z4386,Z7735,(R u93 Z1292 93)⟩,⟨Z2038,(R (R (R Z5031 u12 12) u76 76) u103 103),Z2038,Z2038⟩,⟨Z2752,Z6128,Z2752,Z2752⟩⟩,⟨⟨Z505,Z3794,Z7084,Z505⟩,⟨Z1412,Z4618,Z1412,Z1412⟩,⟨Z2215,Z5303,Z2215,Z2215⟩,⟨Z2882,Z6405,Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4014 u72 72),Z7378,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R (R Z4828 u72 72) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2336 45),(R (R Z5715 u100 100) u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3098 124),Z6556,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3420,Z6795,(R u1 Z103 1)⟩,⟨Z1147,(R Z4183 u126 126),(R Z7639 u24 24),Z1147⟩,⟨Z1924,(R (R Z4978 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u113 Z2557 113),Z5998,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z308,Z3645,Z6866,Z308⟩,⟨Z1341,Z4471,Z7772,Z1341⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z5052 u12 12) u76 76) u126 126),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R Z2782 u126 126),Z6180,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z557,Z3845,Z7123,Z557⟩,⟨(R u29 Z1483 29),Z4692,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2239,Z5477,Z2239,Z2239⟩,⟨Z2942,(R Z6449 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4049 u12 12) u76 76),(R Z7506 u24 24),(R Z933 u84 84)⟩,⟨(R u80 Z1649 80),(R (R Z4874 u72 72) u126 126),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2394 45),(R (R (R Z5766 u100 100) u103 103) u126 126),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3170 64),Z6608,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3278 64),Z6674,(R u1 Z18 1)⟩,⟨(R u20 Z997 20),(R (R Z4087 u12 12) u76 76),Z7541,(R u20 Z997 20)⟩,⟨(R Z1759 u100 100),(R (R Z4914 u12 12) u76 76),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2482 u128 128),Z5807,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3505,Z6816,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1184,Z4235,(R Z7668 u24 24),Z1184⟩,⟨Z1967,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1967,Z1967⟩,⟨(R u113 Z2614 113),Z6052,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3708,(R Z6971 u24 24),(R Z375 u16 16)⟩,⟨Z1374,Z4534,Z7810,Z1374⟩,⟨Z2159,(R (R Z5170 u103 103) u126 126),Z2159,Z2159⟩,⟨Z2822,Z6252,Z2822,Z2822⟩⟩,⟨⟨(R u80 Z708 80),Z3879,Z7216,(R u80 Z708 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),Z5577,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3019,(R Z6488 u24 24),Z3019,Z3019⟩⟩⟩,⟨⟨⟨Z35,Z3328,Z6734,Z35⟩,⟨(R u93 Z1083 93),(R (R Z4107 u12 12) u76 76),(R Z7571 u24 24),(R u93 Z1083 93)⟩,⟨(R Z1815 u100 100),(R (R Z4932 u12 12) u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2511 113),Z5853,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z249,Z3568,Z6834,Z249⟩,⟨(R Z1251 u72 72),Z4350,Z7703,(R Z1251 u72 72)⟩,⟨Z2000,(R (R (R Z5017 u12 12) u76 76) u100 100),Z2000,Z2000⟩,⟨(R u113 Z2714 113),Z6088,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z466,Z3756,Z7022,Z466⟩,⟨Z1396,(R Z4588 u100 100),Z1396,Z1396⟩,⟨Z2191,Z5253,Z2191,Z2191⟩,⟨Z2852,Z6367,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z813 80),(R Z3990 u72 72),Z7326,(R u80 Z813 80)⟩,⟨(R u29 Z1554 29),(R (R Z4766 u72 72) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2323 109),(R Z5652 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3043,Z6534,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,Z6765,(R u65 Z68 65)⟩,⟨Z1134,Z4147,Z7606,Z1134⟩,⟨Z1833,(R (R Z4965 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2529 49),Z5980,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3617,Z6852,Z292⟩,⟨Z1315,Z4402,Z7743,Z1315⟩,⟨Z2043,(R (R Z5036 u12 12) u76 76),Z2043,Z2043⟩,⟨Z2756,Z6138,Z2756,Z2756⟩⟩,⟨⟨(R Z509 u76 76),Z3813,Z7096,(R Z509 u76 76)⟩,⟨(R u20 Z1418 20),(R Z4631 u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2223,Z5309,Z2223,Z2223⟩,⟨Z2889,Z6415,Z2889,Z2889⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4020 u72 72) u103 103),Z7490,(R u20 Z894 20)⟩,⟨(R u93 Z1592 93),(R Z4850 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),(R Z5728 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3102 124),Z6572,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3430,Z6799,(R u65 Z117 65)⟩,⟨Z1164,Z4188,(R Z7644 u24 24),Z1164⟩,⟨Z1940,(R (R Z4982 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u49 Z2576 49),Z6004,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z322,Z3671,Z6872,Z322⟩,⟨Z1347,Z4491,Z7777,Z1347⟩,⟨(R (R Z2082 u72 72) u100 100),Z5060,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R Z2786 u126 126),Z6190,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z562 u76 76),Z3850,Z7137,(R Z562 u76 76)⟩,⟨(R u93 Z1487 93),(R Z4703 u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2243,Z5499,Z2243,Z2243⟩,⟨Z2965,(R Z6456 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R u20 Z942 20),(R (R Z4055 u12 12) u76 76),(R Z7510 u24 24),(R u20 Z942 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4881 u72 72) u103 103) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2398 45),(R (R Z5772 u100 100) u126 126),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,Z6620,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R Z3285 u60 60) 64),Z6682,(R u65 Z22 65)⟩,⟨(R u20 Z1004 20),(R (R (R Z4091 u12 12) u76 76) u103 103),Z7546,(R u20 Z1004 20)⟩,⟨Z1763,(R (R (R Z4919 u12 12) u76 76) u126 126),Z1763,Z1763⟩,⟨(R u49 Z2495 49),(R Z5823 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z3527,(R Z6821 u24 24),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1195,Z4240,(R Z7675 u24 24),Z1195⟩,⟨Z1972,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1972,Z1972⟩,⟨Z2626,Z6060,Z2626,Z2626⟩⟩,⟨⟨Z406,Z3719,(R Z6975 u24 24),Z406⟩,⟨Z1382,Z4539,Z7833,Z1382⟩,⟨Z2176,Z5186,Z2176,Z2176⟩,⟨Z2835,Z6272,Z2835,Z2835⟩⟩,⟨⟨Z722,Z3884,Z7257,Z722⟩,⟨(R u29 Z1507 29),(R (R (R (R Z4741 u12 12) u72 72) u76 76) u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2310 45),Z5593,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3023 u60 60),Z6502,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,Z6739,(R u1 Z39 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z4115 u12 12) u76 76) u126 126),(R Z7576 u24 24),(R Z1116 u24 24)⟩,⟨Z1821,(R (R Z4952 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2515 113),(R Z5871 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3575,Z6839,Z261⟩,⟨(R u29 Z1255 29),Z4356,Z7710,(R u29 Z1255 29)⟩,⟨Z2030,(R (R Z5022 u12 12) u76 76),Z2030,Z2030⟩,⟨Z2734,Z6114,Z2734,Z2734⟩⟩,⟨⟨(R Z483 u12 12),Z3762,Z7055,(R Z483 u12 12)⟩,⟨Z1403,Z4595,Z1403,Z1403⟩,⟨Z2199,Z5267,Z2199,Z2199⟩,⟨Z2867,Z6382,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4002 u72 72),(R Z7340 u24 24),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1564 29),(R (R Z4803 u72 72) u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2328 109),(R Z5681 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3081 124),Z6540,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨Z88,Z3393,Z6770,Z88⟩,⟨Z1138,Z4155,Z7620,Z1138⟩,⟨Z1837,(R (R (R Z4969 u12 12) u76 76) u100 100),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z5988,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3632,Z6857,(R Z296 u72 72)⟩,⟨Z1323,Z4418,Z7749,Z1323⟩,⟨Z2047,(R (R Z5041 u12 12) u76 76),Z2047,Z2047⟩,⟨Z2763,Z6148,Z2763,Z2763⟩⟩,⟨⟨Z528,Z3823,(R Z7107 u24 24),Z528⟩,⟨(R u124 Z1446 124),(R (R Z4642 u103 103) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2230,Z5449,Z2230,Z2230⟩,⟨(R u49 Z2895 49),Z6426,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z901,(R Z4034 u72 72),Z7495,Z901⟩,⟨Z1606,(R (R Z4859 u72 72) u100 100),Z1606,Z1606⟩,⟨(R u109 Z2362 109),(R (R Z5753 u100 100) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6580,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3455,Z6803,(R u65 Z127 65)⟩,⟨(R Z1170 u24 24),Z4206,(R Z7652 u24 24),(R Z1170 u24 24)⟩,⟨Z1947,(R (R Z4986 u12 12) u76 76),Z1947,Z1947⟩,⟨(R u49 Z2586 49),Z6012,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z343,Z3679,Z6878,Z343⟩,⟨Z1354,Z4498,Z7785,Z1354⟩,⟨(R u109 Z2115 109),Z5072,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2797,Z6208,Z2797,Z2797⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3855,Z7150,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R Z4714 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2263 u60 60),Z5516,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z2970 u60 60),(R Z6464 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z962,(R (R Z4067 u12 12) u76 76),Z7516,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4890 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2420 109),(R Z5778 u100 100),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3237,Z6634,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,Z6694,(R u65 Z26 65)⟩,⟨Z1042,(R (R Z4096 u12 12) u76 76),Z7554,Z1042⟩,⟨Z1787,(R (R Z4924 u12 12) u76 76),Z1787,Z1787⟩,⟨(R u49 Z2500 49),(R Z5831 u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z218,Z3536,(R Z6825 u24 24),Z218⟩,⟨Z1199,Z4251,Z7689,Z1199⟩,⟨Z1976,(R (R Z5008 u12 12) u76 76),Z1976,Z1976⟩,⟨(R Z2649 u60 60),Z6070,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3726,Z6984,(R u65 Z440 65)⟩,⟨Z1386,(R Z4548 u126 126),Z1386,Z1386⟩,⟨Z2182,Z5229,Z2182,Z2182⟩,⟨(R Z2839 u103 103),Z6284,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z747 u16 16),Z3888,Z7285,(R Z747 u16 16)⟩,⟨(R u93 Z1527 93),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),(R Z5627 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3029 124),Z6510,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3355,Z6744,(R u1 Z44 1)⟩,⟨Z1120,(R (R Z4119 u12 12) u76 76),Z7583,Z1120⟩,⟨Z1825,(R (R (R Z4956 u12 12) u76 76) u100 100),Z1825,Z1825⟩,⟨(R u113 Z2519 113),Z5958,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z269,Z3593,Z6843,Z269⟩,⟨(R u29 Z1267 29),Z4374,Z7724,(R u29 Z1267 29)⟩,⟨Z2034,(R (R (R Z5027 u12 12) u76 76) u126 126),Z2034,Z2034⟩,⟨Z2745,Z6120,Z2745,Z2745⟩⟩,⟨⟨Z495,Z3769,Z7060,Z495⟩,⟨Z1408,Z4608,Z1408,Z1408⟩,⟨Z2209,(R Z5288 u103 103),Z2209,Z2209⟩,⟨Z2873,Z6392,Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4009 u72 72) u100 100),Z7362,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),(R Z4812 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),Z5698,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3088 124),Z6548,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3401,Z6774,(R u1 Z92 1)⟩,⟨Z1143,Z4167,(R Z7634 u24 24),Z1143⟩,⟨(R u45 Z1885 45),(R (R Z4973 u12 12) u76 76),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2553 113),Z5992,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3639,Z6861,Z300⟩,⟨Z1329,Z4451,Z7761,Z1329⟩,⟨Z2053,(R (R Z5046 u12 12) u76 76),Z2053,Z2053⟩,⟨Z2773,Z6156,Z2773,Z2773⟩⟩,⟨⟨(R Z536 u12 12),Z3830,(R Z7113 u24 24),(R Z536 u12 12)⟩,⟨(R u29 Z1473 29),(R Z4668 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,(R Z5469 u100 100),Z2235,Z2235⟩,⟨(R u113 Z2928 113),Z6434,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z929,(R (R Z4044 u72 72) u126 126),(R Z7502 u24 24),Z929⟩,⟨(R u80 Z1640 80),(R (R Z4867 u72 72) u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2384 45),(R (R Z5759 u100 100) u126 126),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6592,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z139,Z3462,Z6808,Z139⟩,⟨Z1175,(R Z4215 u100 100),(R Z7656 u24 24),Z1175⟩,⟨Z1951,(R (R Z4991 u12 12) u76 76),Z1951,Z1951⟩,⟨(R u49 Z2590 49),Z6018,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3684,Z6896,(R (R Z350 u72 72) u103 103)⟩,⟨Z1358,(R Z4514 u100 100),Z7797,Z1358⟩,⟨Z2133,Z5122,Z2133,Z2133⟩,⟨Z2809,Z6216,Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3866,Z7159,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z4720,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5531,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z2986 124),(R Z6472 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4075 u12 12) u76 76),Z7523,(R Z983 u84 84)⟩,⟨Z1733,(R (R Z4906 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u64 Z2447 64),(R (R Z5784 u100 100) u126 126),(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨(R Z3261 u128 128),Z6644,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36793 ok36793)
