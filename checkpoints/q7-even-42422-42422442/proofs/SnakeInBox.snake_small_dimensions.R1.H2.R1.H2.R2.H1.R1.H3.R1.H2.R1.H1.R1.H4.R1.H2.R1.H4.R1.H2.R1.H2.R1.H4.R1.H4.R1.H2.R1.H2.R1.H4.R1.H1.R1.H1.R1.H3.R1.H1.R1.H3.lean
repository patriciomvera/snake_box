import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s39123 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372063017957162926262) (lf 130851950936086) (lf 57349)) (node (lf 30239724216359) (lf 9664225296) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943860034904130) (lf 136350046027806) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1826975) (lf 1080963973644025910) (lf 1826975) (lf 1826975))) (node (node (lf 11208417415) (lf 17114783967) (lf 8560262135479863541828) (lf 11208417415)) (node (lf 11068532865973856010252) (lf 17046683683) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14564270217) (lf 112163071557696) (lf 14564270217) (lf 14564270217)) (node (lf 16577847527) (lf 828747552983023628) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956875) (lf 3490079) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 918841539252813888) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 9297969747952281223198) (lf 1744981) (lf 1744981)) (node (lf 130307900154029) (lf 1130531060959739942) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145171) (lf 3391835) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104751533025017898) (lf 6420223621556246741008) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 66526963769429) (lf 9372026945722454507560) (lf 66526963769429) (lf 66526963769429)) (node (lf 9224480056519836713138) (lf 78074452492296) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597575) (lf 13872496542763149099064) (lf 7969822192339821985828) (lf 1597575)) (node (lf 8486322024707362447522) (lf 10603749406) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670170696942895236) (lf 139649252048936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 9372026963314640552008) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454789) (lf 139654621692096) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142328842320922066958) (lf 819747502097350696) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12249124504285601153036) (lf 116561923440716) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 108807751488355205487820840) (lf 747682760227078164) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 149534722342920) (lf 3359023) (lf 149534722342920) (lf 149534722342920)) (node (lf 135802102669479) (lf 1080976068271767587) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 6641602578033813061672) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826572574827) (lf 16846258284) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 156136825651220) (lf 3211625) (lf 156136825651220) (lf 156136825651220)) (node (lf 4094074925) (lf 6715398548333900709904) (lf 4094074925) (lf 4094074925)) (node (lf 778333) (lf 7527172396562072010796) (lf 778333) (lf 778333)) (node (lf 136905641320661) (lf 130851011411976) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630683653) (lf 136905641107641) (lf 7969822193439333613606) (lf 4630683653)) (node (lf 92919941079177) (lf 12886237248) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503777927) (lf 105564793733166) (lf 15503777927) (lf 15503777927)) (node (lf 7852630117) (lf 9298276023513268551766) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 3691405331) (lf 878297596391964716) (lf 3691405331) (lf 3691405331)) (node (lf 1630351) (lf 138552827412566) (lf 1630351) (lf 1630351)) (node (lf 132506789159081) (lf 10403102742) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10134659219) (lf 3506497) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 131952334995552) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426915254295) (lf 7084360464600666636328) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114718443) (lf 1130512371275055172) (lf 17114718443) (lf 17114718443))) (node (node (lf 1573022) (lf 3506545) (lf 1573022) (lf 1573022)) (node (lf 8523341855) (lf 9297978747454954586128) (lf 8523341855) (lf 8523341855)) (node (lf 1728715) (lf 9372080991117006307372) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618382004) (lf 9076770936559321677832) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 2617319431) (lf 68727329366077) (lf 129756868477016) (lf 2617319431)) (node (lf 3154485291) (lf 14362894422) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 12080382004) (lf 119310502125765) (lf 119310502125765)) (node (lf 9003074085041038983332) (lf 1130512367248523272) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 3457297) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 1116999921649516590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13758963857) (lf 7822176178857304195102) (lf 13758963857) (lf 13758963857)) (node (lf 1941613) (lf 1130511269615927332) (lf 1941613) (lf 1941613))) (node (node (lf 116558232961156) (lf 3244363) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288703145) (lf 105562780467216) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804653068487) (lf 900812290893873192) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175194345) (lf 1130538759688732742) (lf 16175194345) (lf 16175194345))) (node (node (lf 88255274414891845003001860) (lf 3391869) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028280) (lf 9298239956233342550032) (lf 175926223028280) (lf 175926223028280)) (node (lf 1024093) (lf 9150485879449511854132) (lf 1024093) (lf 1024093)) (node (lf 140204444672215) (lf 108861181181966) (lf 140204444672215) (lf 140204444672215))))) (node (node (node (node (lf 155655) (lf 66528440393817) (lf 9002758795676143108132) (lf 155655)) (node (lf 88859811084653856798556166) (lf 774708755769425936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 95668786282536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 9298077853035035983936) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1122313) (lf 17114833137) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 774708756708950046) (lf 95119165653132) (lf 95119165653132)) (node (lf 1663051) (lf 131954281152576) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1130537656284774412) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745239183) (lf 3309861) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508503) (lf 918844288233209928) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610133) (lf 9150485867354883948574) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104396091565) (lf 1130538757541249062) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782145159) (lf 3440993) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056383) (lf 8855193839290336739344) (lf 2056383) (lf 2056383)) (node (lf 12691900407449987498068) (lf 9297942734051098345516) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727329415253) (lf 7231862342004387381256) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1335443) (lf 136905775554745) (lf 7969885242734605287460) (lf 1335443)) (node (lf 1384489) (lf 11544059948) (lf 1384489) (lf 1384489)) (node (lf 56630687883271) (lf 105564659515436) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892515) (lf 9371900864724097204300) (lf 1892515) (lf 1892515))) (node (node (lf 900799099506311300) (lf 3195139) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384971431) (lf 900812289283219496) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758931085) (lf 136353133035596) (lf 13758931085) (lf 13758931085)) (node (lf 108807751488355205353373736) (lf 1130504671472320532) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9731956877) (lf 3359031) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418967) (lf 1144026468625399884) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 9150359772062875484200) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826572574767) (lf 16846323828) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1288063580368977934) (lf 3342697) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8389107757) (lf 9297942718657935556624) (lf 8389107757) (lf 8389107757)) (node (lf 1007711) (lf 8855392013067104190508) (lf 1007711) (lf 1007711)) (node (lf 134706483601589) (lf 7969822176946659196936) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074084997) (lf 136904835801273) (lf 108863999754296) (lf 11074084997)) (node (lf 128104447402121) (lf 13422362691) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 117659421818926) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 1130480481410842632) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140957189) (lf 3178761) (lf 1140957189) (lf 1140957189)) (node (lf 12148170899) (lf 900827139401121836) (lf 12148170899) (lf 12148170899)) (node (lf 16040681671) (lf 16912449632) (lf 16040681671) (lf 16040681671)) (node (lf 8855486620552901755048) (lf 1130512368188047382) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161207443) (lf 3195205) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 1117024662070427760) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151126) (lf 7896017203845363302440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773452463) (lf 1130531062973005892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 303139) (lf 3309941) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 9371810759746200797200) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 9371765740242601426990) (lf 1663131) (lf 1663131)) (node (lf 2023543) (lf 129751768203276) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764852231) (lf 16980549869) (lf 135255903092846) (lf 4764852231)) (node (lf 15772000427) (lf 1597536) (lf 15772000427) (lf 15772000427)) (node (lf 15638012103) (lf 139650057355316) (lf 15638012103) (lf 15638012103)) (node (lf 7047274567) (lf 1044920334828765192) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891648401546) (lf 3211543) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 99517816152213) (lf 107214464090164) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 9297915704756752678942) (lf 1728595) (lf 1728595)) (node (lf 68726792478765) (lf 1130522264732368932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1237015) (lf 3457357) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780468) (lf 117657408552976) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076798002144061571222) (lf 9371846801737359360040) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175177961) (lf 1130534362850115672) (lf 16175177961) (lf 16175177961))) (node (node (lf 99517145063557) (lf 3506557) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581241) (lf 92369580261406) (lf 1581241) (lf 1581241)) (node (lf 138553297895628) (lf 9150548929844295155764) (lf 138553297895628) (lf 138553297895628)) (node (lf 136905775308983) (lf 135249460641806) (lf 136905775308983) (lf 136905775308983))))) (node (node (node (node (lf 1106053) (lf 66528440164409) (lf 118758262374436) (lf 1106053)) (node (lf 96218610196615) (lf 918841536031588368) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111478853765) (lf 109962437656616) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 9298113886230101524552) (lf 843877) (lf 843877))) (node (node (lf 9740061023700435124228) (lf 17114734785) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129753983254668) (lf 900827138461597726) (lf 129753983254668) (lf 129753983254668)) (node (lf 15772262603) (lf 112163608428616) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642343) (lf 16845488142) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96217938911367) (lf 3227943) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 1117002671837872200) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 954849988864278558) (lf 119311307530437) (lf 119311307530437)) (node (lf 130307497500845) (lf 16845930564) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963870385950048390) (lf 3539297) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1400987) (lf 6715389541134645952528) (lf 1400987) (lf 1400987)) (node (lf 119311441764553) (lf 810742497369554988) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727597867061) (lf 7231871349203642138632) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 872488965) (lf 136905775456473) (lf 107763280150566) (lf 872488965)) (node (lf 31338833174537) (lf 11677491246) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 117659287601196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 9298122900026426048596) (lf 1990851) (lf 1990851))) (node (node (lf 900812294115631236) (lf 3285391) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1071961176664260774) (lf 963877533915988008) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886822541) (lf 14227865684) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608430249) (lf 1130522263658627092) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731940489) (lf 3359035) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1144030866671910996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 6715398561528040243240) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13503521126143666995246) (lf 1130512370469748792) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671546511) (lf 3162479) (lf 10671546511) (lf 10671546511)) (node (lf 4362592303) (lf 7379508356586416799760) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 9298122878036193493036) (lf 1810643) (lf 1810643)) (node (lf 136905641205941) (lf 8560172030501967134728) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 13221601413) (lf 1040507) (lf 134152767569976) (lf 13221601413)) (node (lf 128105521160329) (lf 13690830915) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 138550143057966) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 1130493675550572552) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020005381) (lf 3326217) (lf 3020005381) (lf 3020005381)) (node (lf 16308920467) (lf 107213927219244) (lf 16308920467) (lf 16308920467)) (node (lf 1071978770662473870) (lf 139654083887216) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449976939) (lf 1130534358420930582) (lf 7449976939) (lf 7449976939))) (node (node (lf 3556941843) (lf 3162439) (lf 3556941843) (lf 3556941843)) (node (lf 94300641436780481776877608) (lf 1135043458626453624) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 122610110881991) (lf 9371756729744811786280) (lf 122610110881991) (lf 122610110881991)) (node (lf 1974385) (lf 1130538759554515012) (lf 1974385) (lf 1974385))) (node (node (lf 1351843) (lf 3277175) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 9298059812248247402512) (lf 12819226783) (lf 12819226783)) (node (lf 6510321741) (lf 7379517383576880857140) (lf 6510321741) (lf 6510321741)) (node (lf 69826975260759) (lf 6124994650483552600078) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 79187223900077411688054791) (lf 2089087) (lf 9002983986652628320312) (lf 79187223900077411688054791)) (node (lf 8633859947400709554314) (lf 16107724912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 116560447045686) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 1130537656016338952) (lf 7449927719) (lf 7449927719))) (node (node (lf 25839664226315) (lf 3391773) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702591025317) (lf 1144021519816441908) (lf 134702591025317) (lf 134702591025317)) (node (lf 102158438002440724053245970) (lf 7527046288075924013086) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727060930605) (lf 16845684774) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47830836371463) (lf 3424597) (lf 47830836371463) (lf 47830836371463)) (node (lf 516157) (lf 138548129792016) (lf 516157) (lf 516157)) (node (lf 1777753) (lf 7896161319033439420456) (lf 1777753) (lf 1777753)) (node (lf 7986913395) (lf 1130534363923857512) (lf 7986913395) (lf 7986913395))) (node (node (lf 125905692565637) (lf 3408255) (lf 125905692565637) (lf 125905692565637)) (node (lf 614467) (lf 100066161770526) (lf 614467) (lf 614467)) (node (lf 6510338079) (lf 9372062981116543303732) (lf 6510338079) (lf 6510338079)) (node (lf 140204310323415) (lf 101165002326036) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 1597573) (lf 66527500640313) (lf 134151425392676) (lf 1597573)) (node (lf 127004935774343) (lf 1116999919636250640) (lf 127004935774343) (lf 127004935774343)) (node (lf 125908377182341) (lf 11275075624) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 1080973869248675912) (lf 1892581) (lf 1892581))) (node (node (lf 9740205152083120300038) (lf 16712081601) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 61026049810447) (lf 1144001175226966046) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679437) (lf 131954818023496) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 1130537656418992142) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6420178585566483398790) (lf 3375405) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104703966975552176150) (lf 954875284275494988) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 1144001175227203614) (lf 117112149942421) (lf 117112149942421)) (node (lf 8855504637150434525356) (lf 16846094424) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269907) (lf 3260771) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 9150359758868735950864) (lf 4362575925) (lf 4362575925)) (node (lf 119311374647496) (lf 9297978762848117375020) (lf 119311374647496) (lf 119311374647496)) (node (lf 68727329300533) (lf 107761266884616) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 1409392645) (lf 16712114393) (lf 130853024677926) (lf 1409392645)) (node (lf 57728185999397) (lf 12214255651) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 138550008840236) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 1144030862041153620) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3350935) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 1116985077504344104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1958091) (lf 139652204838996) (lf 1958091) (lf 1958091)) (node (lf 136904835899561) (lf 1130537656821645332) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1204243) (lf 3375425) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1135024766928781398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834291348) (lf 9150368779262130241576) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192058031) (lf 1130534360702631992) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8191210140077751713934) (lf 3375473) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 9297969740255699828752) (lf 4228309023) (lf 4228309023)) (node (lf 1827027) (lf 9298239971626505338924) (lf 1827027) (lf 1827027)) (node (lf 139104664330421) (lf 9002902895471056437256) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 7231862348606289805445) (lf 2056435) (lf 127556503011396) (lf 7231862348606289805445)) (node (lf 8560118005452542083208) (lf 14228676692) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745161) (lf 109963242962996) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 1130504670667014152) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743115) (lf 3244303) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638464533) (lf 1144008874291871788) (lf 31339638464533) (lf 31339638464533)) (node (lf 1974473) (lf 6420223629252828135454) (lf 1974473) (lf 1974473)) (node (lf 16040960235) (lf 16845668388) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981059645083369476) (lf 3293511) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136901614297269) (lf 94567664025616) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804250415255) (lf 9297978760649094119464) (lf 135804250415255) (lf 135804250415255)) (node (lf 202317723713640) (lf 1130531063107223622) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1351717) (lf 3539321) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 8855391997673941401616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369941) (lf 7822320306140008218676) (lf 8389369941) (lf 8389369941)) (node (lf 69826975031351) (lf 8560027918612425900046) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355786375) (lf 14093884496544902529086) (lf 8560181070686570725444) (lf 13355786375)) (node (lf 11068316684945203691532) (lf 16912449571) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906181) (lf 136351656640566) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 1130484879725854732) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750407) (lf 3522845) (lf 25840603750407) (lf 25840603750407)) (node (lf 1098979476296319140) (lf 1116999922186387510) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16309215443) (lf 9371720695450234617886) (lf 16309215443) (lf 16309215443)) (node (lf 110016382146554406048989228) (lf 891803996086911014) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10256777044238822162438) (lf 3178841) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516147) (lf 7822131135164449013776) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 1116985074618466344) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662515) (lf 1130537662861443182) (lf 16443662515) (lf 16443662515))) (node (node (lf 8412490009117514285188) (lf 3539327) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 116558836432926) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 9371846809433940754486) (lf 1827031) (lf 1827031)) (node (lf 9372063017957968363734) (lf 101165136543766) (lf 9372063017957968363734) (lf 9372063017957968363734)))))) (node (node (node (node (node (lf 155653) (lf 9372058511608756486326) (lf 91270471270436) (lf 155653)) (node (lf 30239724199943) (lf 13087408144) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926090784102505085681668) (lf 138549069316126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 1116992771199860790) (lf 17114587295) (lf 17114587295))) (node (node (lf 13355901063) (lf 17114718431) (lf 8560262136579375169606) (lf 13355901063)) (node (lf 95119232770189) (lf 17046986878) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012041) (lf 116561118134336) (lf 15638012041) (lf 15638012041)) (node (lf 16040911047) (lf 972862741059141644) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365063) (lf 3178789) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424767508531) (lf 1080971125838446656) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135158341) (lf 819742000042917918) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104396091621) (lf 1130533259983028262) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100615985488007) (lf 3318163) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 6715371526736136437776) (lf 1564851) (lf 1564851)) (node (lf 66526426865737) (lf 9372080988917983051816) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007157) (lf 81372987424776) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1204363) (lf 16712130805) (lf 9002839860469435924516) (lf 1204363)) (node (lf 8486285992611741450374) (lf 13087522846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 95669054717996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 9298276015816687157320) (lf 1925351) (lf 1925351))) (node (node (lf 110512261111941) (lf 138555110064320) (lf 110512261111941) (lf 110512261111941)) (node (lf 11142328850567594852366) (lf 864783498371137576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980293) (lf 117661435084876) (lf 13758980293) (lf 13758980293)) (node (lf 108807456308923179341512744) (lf 1130494775867523092) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 149534722326536) (lf 3457327) (lf 149534722326536) (lf 149534722326536)) (node (lf 135802102669463) (lf 1117004870861127756) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 6715389554328785485864) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856929839) (lf 15973179502) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 156136825651212) (lf 3228009) (lf 156136825651212) (lf 156136825651212)) (node (lf 499765) (lf 7527055287578597376016) (lf 499765) (lf 499765)) (node (lf 1007709) (lf 9150485875051465343020) (lf 1007709) (lf 1007709)) (node (lf 136905641320629) (lf 134149546344456) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 4630814725) (lf 16712016089) (lf 9002839861568947552294) (lf 4630814725)) (node (lf 128104447402149) (lf 12885450816) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 109962840309806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 1144046255204073568) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140957195) (lf 3547567) (lf 1140957195) (lf 1140957195)) (node (lf 7717969971) (lf 810742501865848876) (lf 7717969971) (lf 7717969971)) (node (lf 1958111) (lf 139652339056726) (lf 1958111) (lf 1958111)) (node (lf 136904835670185) (lf 16845553686) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12013707411) (lf 3522881) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 131954482479200) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426780905495) (lf 7379508369780556333096) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203773485231) (lf 972885282054144068) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12886196368) (lf 3539313) (lf 12886196368) (lf 12886196368)) (node (lf 12953575607) (lf 9371765723749927010320) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 7527091332868290822190) (lf 2056403) (lf 2056403)) (node (lf 9150688575524852891828) (lf 90169349013516) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 4764803079) (lf 14020088513050675347516) (lf 130856380121176) (lf 4764803079)) (node (lf 7181033515) (lf 786467) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 131953475846196) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 972862740790706184) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3522833) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593337364) (lf 1135014320159031342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174915729) (lf 756691605259616286) (lf 16174915729) (lf 16174915729)) (node (lf 68727060930667) (lf 891802896575283236) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 116560313360530) (lf 3293515) (lf 116560313360530) (lf 116560313360530)) (node (lf 136902151184565) (lf 109960827043856) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804116066455) (lf 8855337967672552390696) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194345) (lf 1044953871208480856) (lf 16175194345) (lf 16175194345))) (node (node (lf 99517413531813) (lf 3416479) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223011896) (lf 9372026932528314974224) (lf 175926223011896) (lf 175926223011896)) (node (lf 14832804045) (lf 9298059832039456702516) (lf 14832804045) (lf 14832804045)) (node (lf 140204444672183) (lf 118756785979406) (lf 140204444672183) (lf 140204444672183))))) (node (node (node (node (lf 286727) (lf 66528440393785) (lf 101166076067876) (lf 286727)) (node (lf 88859811120682653817520134) (lf 878297594512916496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 98967321215016) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556818524) (lf 7896161336625625464904) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 22541129293831) (lf 17114833089) (lf 22541129293831) (lf 22541129293831)) (node (lf 129753983303844) (lf 878296495940796446) (lf 129753983303844) (lf 129753983303844)) (node (lf 7181279307) (lf 136352327729216) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 1130485979371716622) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 3326245) (lf 96217938911371) (lf 96217938911371)) (node (lf 30239992635415) (lf 954873077803057187) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 9298059819944828796958) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057627309) (lf 12349300792) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 819742003734659206) (lf 3473761) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466539) (lf 9150341744470226436112) (lf 1466539) (lf 1466539)) (node (lf 12691900403601495457864) (lf 6715425585324827770924) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 68727329415221) (lf 7969732104954111623176) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1597587) (lf 16712130793) (lf 8560181053094384680996) (lf 1597587)) (node (lf 31338833174565) (lf 13087637548) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504451858498) (lf 109962706092076) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990891) (lf 9150548943038434689100) (lf 1990891) (lf 1990891))) (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015105872015) (lf 900827139132686376) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906611405) (lf 138552156323916) (lf 15906611405) (lf 15906611405)) (node (lf 132506789404841) (lf 882790749048438804) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956873) (lf 3424567) (lf 9731956873) (lf 9731956873)) (node (lf 105015642742935) (lf 963886881576763476) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206549) (lf 9297933724652820332584) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826438324271) (lf 16510050422) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1288081172555022350) (lf 3359083) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1024061) (lf 9371729694952907980816) (lf 1024061) (lf 1024061)) (node (lf 680011) (lf 9298113870836938735660) (lf 680011) (lf 680011)) (node (lf 139104933028053) (lf 9002839845076273135624) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 13221568645) (lf 9187586568371679461560) (lf 118759604551736) (lf 13221568645)) (node (lf 101716168319113) (lf 13423370312) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 11677728814) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 1130481580922486792) (lf 6778560549) (lf 6778560549))) (node (node (lf 3020038157) (lf 3211529) (lf 3020038157) (lf 3020038157)) (node (lf 16308936883) (lf 918828892922937388) (lf 16308936883) (lf 16308936883)) (node (lf 13624729743) (lf 17046683744) (lf 13624729743) (lf 13624729743)) (node (lf 9150634525732254580904) (lf 1130522263792844822) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161436819) (lf 3260741) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 1135039055815114787) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441748167) (lf 810740298346299432) (lf 119311441748167) (lf 119311441748167)) (node (lf 16040911023) (lf 1130533261996294212) (lf 16040911023) (lf 16040911023))) (node (node (lf 319523) (lf 3342709) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 7527172381168909221904) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956932425629850) (lf 954858784957300782) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511255) (lf 8707745985290935238668) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 2617434119) (lf 16980549853) (lf 7305793459875714990136) (lf 2617434119)) (node (lf 11745452171) (lf 16107044899) (lf 11745452171) (lf 11745452171)) (node (lf 13490512009) (lf 105565330604086) (lf 13490512009) (lf 13490512009)) (node (lf 7047274535) (lf 1130531058946473992) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891447050372) (lf 3277079) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 1080962877555081268) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839167571) (lf 9371702681051725103134) (lf 5839167571) (lf 5839167571)) (node (lf 68727060930661) (lf 1130537657895387172) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 30238650327059) (lf 3490125) (lf 30238650327059) (lf 30238650327059)) (node (lf 1116994424628740264) (lf 9664462864) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 9076770979996205891734) (lf 918826689403387944) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1974509) (lf 1130537661385048152) (lf 1974509) (lf 1974509))) (node (node (lf 125906229469349) (lf 3539325) (lf 125906229469349) (lf 125906229469349)) (node (lf 1597507) (lf 94568603549726) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 9371909858729212428340) (lf 1826911) (lf 1826911)) (node (lf 140204310421719) (lf 8560172033800502018062) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1138821) (lf 66528306077785) (lf 127554355527716) (lf 1138821)) (node (lf 127005338443943) (lf 954870333050617872) (lf 127005338443943) (lf 127005338443943)) (node (lf 125907571875973) (lf 112161460944936) (lf 125907571875973) (lf 125907571875973)) (node (lf 942181) (lf 8855401035659521736776) (lf 942181) (lf 942181))) (node (node (lf 9740205138888510980100) (lf 16980582641) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 918841536971112478) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 116561655005256) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642341) (lf 1130522263255973902) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10671480967) (lf 3260711) (lf 10671480967) (lf 10671480967)) (node (lf 93694038668630720082395158) (lf 1135017070347386952) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771155) (lf 9371909846634584522782) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104127393965) (lf 13288824902) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386419851398) (lf 3162467) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056363) (lf 7379472327789397770256) (lf 2056363) (lf 2056363)) (node (lf 136903762043093) (lf 9297969755648862617644) (lf 136903762043093) (lf 136903762043093)) (node (lf 66528306044981) (lf 7969741112153366380552) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 1409359877) (lf 136905775456441) (lf 108862791794726) (lf 1409359877)) (node (lf 57728185999399) (lf 13087653934) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736550504384708614) (lf 11543511084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990819) (lf 9371909876321398472788) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3293443) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 92369916264488) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629901) (lf 131955623329876) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803301) (lf 1044920335634071572) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731940489) (lf 3391803) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 117660831187030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 7379481348182792060968) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194347) (lf 1130522266074546232) (lf 16175194347) (lf 16175194347))) (node (node (lf 14966579351) (lf 3211631) (lf 14966579351) (lf 14966579351)) (node (lf 4362592287) (lf 7822230214356251344912) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 1080958476085887020) (lf 1810635) (lf 1810635)) (node (lf 136905641074869) (lf 7969885227341442498568) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 11074183301) (lf 1007723) (lf 135252279214136) (lf 11074183301)) (node (lf 828755251310133384) (lf 13691805772) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745221) (lf 139649654702126) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 1130494775062216712) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167489029) (lf 3178765) (lf 5167489029) (lf 5167489029)) (node (lf 8929043885775664726162) (lf 1116987276527599660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1679561) (lf 138555109113976) (lf 1679561) (lf 1679561)) (node (lf 7315742795) (lf 1130537656955863062) (lf 7315742795) (lf 7315742795))) (node (node (lf 5704425491) (lf 3211591) (lf 5704425491) (lf 5704425491)) (node (lf 11511308765289750364200) (lf 1144052856904466556) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 122610110881943) (lf 7379517376979811090472) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856946281) (lf 972886381565771846) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1368227) (lf 3342711) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 9371846788543219826704) (lf 17114325167) (lf 17114325167)) (node (lf 8389402717) (lf 7896026217641687826484) (lf 8389402717) (lf 8389402717)) (node (lf 69826975260727) (lf 82472901722126) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 9597689991) (lf 69826975227999) (lf 9076770962947600744504) (lf 9597689991)) (node (lf 1417261) (lf 16644333688) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 117659958689846) (lf 14564270277) (lf 14564270277)) (node (lf 7986798663) (lf 1130538755527983112) (lf 7986798663) (lf 7986798663))) (node (node (lf 25839664226311) (lf 3440925) (lf 25839664226311) (lf 25839664226311)) (node (lf 134702591025301) (lf 878307492667850806) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 774706003769131038) (lf 14430150867) (lf 14430150867)) (node (lf 62129722466349) (lf 1130504672680280102) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447049751) (lf 3539285) (lf 47832447049751) (lf 47832447049751)) (node (lf 499763) (lf 139647641436176) (lf 499763) (lf 499763)) (node (lf 53332287348821) (lf 954855486422417448) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986896979) (lf 1130537662458789992) (lf 7986896979) (lf 7986896979))) (node (node (lf 125906229436549) (lf 3441023) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 105563719991326) (lf 680003) (lf 680003)) (node (lf 8523604055) (lf 9372080995515052818484) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323383) (lf 9002983966861419020308) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 1138823) (lf 13872496543863466164312) (lf 135250937036836) (lf 1138823)) (node (lf 100617059360903) (lf 1135014318145765392) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 131952670539816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 1117002666804510792) (lf 1925349) (lf 1925349))) (node (node (lf 9740205152083120300036) (lf 139654890193136) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 61026049777679) (lf 1144021518340046878) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 136352864600136) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642281) (lf 1130485979774369812) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3391789) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 963882483530252364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510599237829) (lf 9298239963929923944478) (lf 121510599237829) (lf 121510599237829)) (node (lf 9298240007368015970476) (lf 15570526312) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1269899) (lf 3309923) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 9297933711458680799248) (lf 4362575917) (lf 4362575917)) (node (lf 136354006221012) (lf 9371765739143089799212) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727329169461) (lf 108860778528776) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2483134469) (lf 16712114361) (lf 134151559610406) (lf 2483134469)) (node (lf 57727112224777) (lf 12215148598) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 139649520484396) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 9372062998708729348180) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1134999476013858856) (lf 1466419) (lf 1466419)) (node (lf 1663119) (lf 14362083414) (lf 1663119) (lf 1663119)) (node (lf 128108474212521) (lf 1130538756333289492) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1543675923) (lf 3408193) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1144031961552699459) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 9297942731852075089960) (lf 1761367) (lf 1761367)) (node (lf 17114734831) (lf 1130537659237564472) (lf 17114734831) (lf 17114734831))) (node (node (lf 12953313425) (lf 3408241) (lf 12953313425) (lf 12953313425)) (node (lf 8523341879) (lf 9371756716550672252944) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 9372026947921477763116) (lf 1827019) (lf 1827019)) (node (lf 134705544077493) (lf 8560262102494514708488) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1105927) (lf 2056427) (lf 118760544075846) (lf 1105927)) (node (lf 1044936279962468488) (lf 14362001443) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12101532535098123534404) (lf 112162266251316) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16443547845) (lf 882790748243132424) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835723) (lf 3293455) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 1144021519279570988) (lf 64325255864357) (lf 64325255864357)) (node (lf 1646737) (lf 6641584558137745408030) (lf 1646737) (lf 1646737)) (node (lf 15906726091) (lf 828752501791981604) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283283) (lf 3342663) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719529) (lf 95667175669776) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116164807) (lf 7379562412976084877352) (lf 135804116164807) (lf 135804116164807)) (node (lf 202317723697256) (lf 1130533262130511942) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 9298113855443775946768) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 761941) (lf 7896107282434980642868) (lf 761941) (lf 761941)) (node (lf 113038991888536552793096246) (lf 91268994875406) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 10134610055) (lf 14093884496544902398014) (lf 8707755023276515573828) (lf 10134610055)) (node (lf 11068532865973856059428) (lf 16912769148) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502109321) (lf 138550679928886) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 738675560435449868) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448974183116652550) (lf 3359007) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1098979476296319124) (lf 1135014320695902262) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430134419) (lf 783713203023888414) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091627) (lf 1130512369261789222) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 84023517546408279781031942) (lf 3211609) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516139) (lf 9150296708473952649232) (lf 516139) (lf 516139)) (node (lf 66526963769431) (lf 1134999473396383784) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880275) (lf 1130538762373087342) (lf 16577880275) (lf 16577880275))) (node (node (lf 8412526037914533249156) (lf 117660831105059) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 117658348077086) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 7896125297933001785398) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957968363702) (lf 108861718052886) (lf 9372063017957968363702) (lf 9372063017957968363702)))))) (node (node (node (node (node (lf 286725) (lf 2039929) (lf 7231871364596804927524) (lf 286725)) (node (lf 56628540203047) (lf 878288798419763216) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 139648580960286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 1144014369366736950) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13356032135) (lf 9408965512754617893054) (lf 9003056061838852423768) (lf 13356032135)) (node (lf 130303739125925) (lf 17046683715) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 117660629778496) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 1130522263121756172) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938927759) (lf 3195173) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772698647) (lf 1135014321366990912) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610181) (lf 7527172388865490616350) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057823917) (lf 1130534359494672422) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171532423) (lf 3375457) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 7527028265980833103888) (lf 1564843) (lf 1564843)) (node (lf 66526963769417) (lf 7822203208151649861676) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727597867123) (lf 8559955857719852957704) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1335435) (lf 136905775554793) (lf 7305793448880598712356) (lf 1335435)) (node (lf 8486322021408760414342) (lf 11275624488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 98967589650476) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 9372062992111659581512) (lf 1990887) (lf 1990887))) (node (node (lf 110512261177481) (lf 3162371) (lf 110512261177481) (lf 110512261177481)) (node (lf 11142328850567594819598) (lf 900812289282998307) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832738501) (lf 13690994764) (lf 14832738501) (lf 14832738501)) (node (lf 108807751456828358694338600) (lf 10403086356) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79724190736521) (lf 3277107) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 1135019269370642508) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771093) (lf 7527046293573482151976) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826572574823) (lf 16846274670) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1279072875734794252) (lf 3260777) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389107765) (lf 7822203192758487072784) (lf 8389107765) (lf 8389107765)) (node (lf 778323) (lf 9371846803936382615596) (lf 778323) (lf 778323)) (node (lf 139104664576213) (lf 7231952413996934955016) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 9463472261) (lf 16712016057) (lf 7305793449980110340134) (lf 9463472261)) (node (lf 101716168335497) (lf 13087801408) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 112161863598126) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 1144050653250650208) (lf 7315693605) (lf 7315693605))) (node (node (lf 42332338626571) (lf 3383707) (lf 42332338626571) (lf 42332338626571)) (node (lf 92487031301390908245950482) (lf 878300894926897196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1826959) (lf 16107044960) (lf 1826959) (lf 1826959)) (node (lf 9150666052579048063176) (lf 1130504671606538262) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161191059) (lf 3547567) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 138551552344160) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215151174) (lf 7527082322370501181480) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16040943791) (lf 1130522266879852612) (lf 16040943791) (lf 16040943791))) (node (node (lf 12886196368) (lf 3195253) (lf 12886196368) (lf 12886196368)) (node (lf 12953575599) (lf 7822284257551779889168) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 819750796135940142) (lf 1728667) (lf 1728667)) (node (lf 9298262528114529304756) (lf 101164465455116) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1543626759) (lf 14020088513050675216444) (lf 129757942218856) (lf 1543626759)) (node (lf 11745468587) (lf 1335392) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 136351522422836) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 972852294557827080) (lf 7449944167) (lf 7449944167))) (node (node (lf 918813498284261508) (lf 3195157) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740197) (lf 918841538447507508) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174882961) (lf 8855193846986918133790) (lf 16174882961) (lf 16174882961)) (node (lf 62129722712141) (lf 1130512369127571492) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 954862087049461892) (lf 3342667) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614280873) (lf 112159850332176) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061571270) (lf 9150485872852442087464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1974511) (lf 1130531064315183192) (lf 1974511) (lf 1974511))) (node (node (lf 95119098552453) (lf 3441021) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575609) (lf 9372062961325334003728) (lf 12953575609) (lf 12953575609)) (node (lf 16980353237) (lf 9371846808334429126708) (lf 16980353237) (lf 16980353237)) (node (lf 136905775440087) (lf 127552879132686) (lf 136905775440087) (lf 136905775440087))))) (node (node (node (node (lf 548871) (lf 66528440295513) (lf 107763145932836) (lf 548871)) (node (lf 88859811120685952352403462) (lf 900809545336029200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 100066832859176) (lf 112713432342661) (lf 112713432342661)) (node (lf 193520556818520) (lf 8855392028460266979400) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 40133315338247) (lf 17114800369) (lf 40133315338247) (lf 40133315338247)) (node (lf 129753983303820) (lf 878297595452440606) (lf 129753983303820) (lf 129753983303820)) (node (lf 12175328511995280900106) (lf 138551351017536) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9076870068535266164902) (lf 1130493675953225742) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480971) (lf 3162407) (lf 10671480971) (lf 10671480971)) (node (lf 65424633258023) (lf 954873085252239432) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400632900) (lf 9150503881753393463326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127590605) (lf 16845832248) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963857191810515078) (lf 3490145) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466523) (lf 9371702673355143708688) (lf 1466523) (lf 1466523)) (node (lf 12691900407449987498056) (lf 7379508371979579588652) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727597867109) (lf 9002749773083725561864) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 7158066364012550996100) (lf 16712130777) (lf 9002902910864219226148) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 11677319203) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027664485213765386246) (lf 112161729380396) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925315) (lf 1144026463994642508) (lf 1925315) (lf 1925315))) (node (node (lf 900812293645844612) (lf 3227907) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384938639) (lf 918826693899681832) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738445) (lf 139651667968076) (lf 14832738445) (lf 14832738445)) (node (lf 136904835915977) (lf 1130511268542185492) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731956873) (lf 3178809) (lf 9731956873) (lf 9731956873)) (node (lf 135802505322663) (lf 116554675683363) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 9371720700947792756776) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826438291503) (lf 16846340214) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1288081174635470870) (lf 3195245) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1564735) (lf 6715425569931664982032) (lf 1564735) (lf 1564735)) (node (lf 12765696389844770111562) (lf 9371900847131911159852) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104933028021) (lf 7305793433487435923464) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 10000375941) (lf 2056315) (lf 127555697705016) (lf 10000375941)) (node (lf 128105521160357) (lf 13690830883) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745223) (lf 131953073193006) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 1130484879457419272) (lf 15906709733) (lf 15906709733))) (node (node (lf 5167521805) (lf 3260681) (lf 5167521805) (lf 5167521805)) (node (lf 12282388627) (lf 918841537910636588) (lf 12282388627) (lf 12282388627)) (node (lf 14966907023) (lf 136355548954736) (lf 14966907023) (lf 14966907023)) (node (lf 9150666052579047833768) (lf 1130531059885998102) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7748434236364146507923) (lf 3293509) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 1135039060579942512) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804250415315) (lf 8855247895680004816936) (lf 135804250415315) (lf 135804250415315)) (node (lf 17114718383) (lf 1130534361507938372) (lf 17114718383) (lf 17114718383))) (node (node (lf 352291) (lf 3162487) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 7822320286348798918672) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 1116988373153349678) (lf 1810525) (lf 1810525)) (node (lf 69827109511223) (lf 8560181039900245147660) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 4764917767) (lf 16980484317) (lf 7969885253729721565240) (lf 4764917767)) (node (lf 15772016811) (lf 16107462768) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 109963377180726) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986864231) (lf 1130533257969762312) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828891648401540) (lf 3326231) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322573461) (lf 1135006073083625524) (lf 134702322573461) (lf 134702322573461)) (node (lf 7718232147) (lf 6420241643651337650206) (lf 7718232147) (lf 7718232147)) (node (lf 62129722662989) (lf 1130538757407031332) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 47830836371475) (lf 3342675) (lf 47830836371475) (lf 47830836371475)) (node (lf 1116998273120780456) (lf 131951059927056) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9076798002144061472918) (lf 8855355982071061905448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1974505) (lf 1130538760896692312) (lf 1974505) (lf 1974505))) (node (node (lf 99517413499013) (lf 3359103) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 95668115193886) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 1135006070466150452) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421687) (lf 90169885884436) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1204357) (lf 66528306077753) (lf 129753378816036) (lf 1204357)) (node (lf 100616656707719) (lf 107212048171024) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377247941) (lf 116559507521576) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 9150548940839411433544) (lf 942183) (lf 942183))) (node (node (lf 79791760605864921497911300) (lf 16980582593) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 25841409253391) (lf 107212987695134) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925323) (lf 117661166649416) (lf 1925323) (lf 1925323)) (node (lf 66527500738633) (lf 1130531059349127182) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11745222791) (lf 3309863) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 1144024269602144328) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 1080950779504492574) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298240007368016167116) (lf 16845946950) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7896026205551422750854) (lf 3195235) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056347) (lf 774698307187736592) (lf 2056347) (lf 2056347)) (node (lf 136903762043081) (lf 9371756731943835041836) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528305913909) (lf 9002758780282980319240) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 2483101701) (lf 136905775325369) (lf 118758396592166) (lf 2483101701)) (node (lf 57727112241161) (lf 12080930868) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430052551) (lf 131952938975276) (lf 14430052551) (lf 14430052551)) (node (lf 8929278100447367282850) (lf 1080980466318442580) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 107213658783784) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854107422429315212) (lf 136353669906516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388457) (lf 1130531059751780372) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1187981) (lf 3522875) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925142) (lf 1080981571400237142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 7822203205952626606120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192090799) (lf 1130531062167699512) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12819095695) (lf 3244399) (lf 12819095695) (lf 12819095695)) (node (lf 8523358271) (lf 810727104206766096) (lf 8523358271) (lf 8523358271)) (node (lf 2056413) (lf 1144008871808598060) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 8560181037701221892104) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221666949) (lf 2072827) (lf 108864805060676) (lf 13221666949)) (node (lf 1044936279962468516) (lf 14228414548) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166948361) (lf 100067638165556) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 10402988040) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167751181) (lf 3162383) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 1135001675037114412) (lf 1482805) (lf 1482805)) (node (lf 1974477) (lf 139654620758136) (lf 1974477) (lf 1974477)) (node (lf 7449960523) (lf 1130538756467507222) (lf 7449960523) (lf 7449960523))) (node (node (lf 3556941829) (lf 3227975) (lf 3556941829) (lf 3556941829)) (node (lf 106115288719541) (lf 86871082516496) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 819747497601056808) (lf 135804250415303) (lf 135804250415303)) (node (lf 1657386792662171752) (lf 1130522267014070342) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1400995) (lf 3424633) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 7822338300747308433424) (lf 17114325151) (lf 17114325151)) (node (lf 794717) (lf 7379562419573154644020) (lf 794717) (lf 794717)) (node (lf 69826975162455) (lf 90169483231246) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 10134560903) (lf 69826975227967) (lf 9076897063737167347768) (lf 10134560903)) (node (lf 59926403964941) (lf 16643981379) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638012101) (lf 12214599734) (lf 15638012101) (lf 15638012101)) (node (lf 7986798631) (lf 698136016963354636) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603766799) (lf 3473693) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322458773) (lf 900827140072210486) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 8855211861385427648542) (lf 16309199059) (lf 16309199059)) (node (lf 68726792429613) (lf 882796796832153638) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 47832446984199) (lf 3359063) (lf 47832446984199) (lf 47832446984199)) (node (lf 499755) (lf 6641539514444890226704) (lf 499755) (lf 499755)) (node (lf 48934106603593) (lf 963862685677174824) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896691) (lf 1130538761970434152) (lf 16577896691) (lf 16577896691))) (node (node (lf 6641602578041397330052) (lf 3473791) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 109961766567966) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 8855337975369133785142) (lf 6376054815) (lf 6376054815)) (node (lf 140204310192311) (lf 90170020102166) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1204359) (lf 13872496543863466033208) (lf 7231952429390097743908) (lf 1204359)) (node (lf 127005875364007) (lf 1143993478645571600) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 136350717116456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 9150666034429723279432) (lf 1990885) (lf 1990885))) (node (node (lf 92918464454791) (lf 139654890193088) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142112669538808283150) (lf 774711505823563816) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249124504285601153092) (lf 138551887888456) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129453998121) (lf 738675560972320788) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9346855575561) (lf 3457325) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730988573316399126) (lf 112161125564492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007239381) (lf 9372026940224896368670) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298240007367613317292) (lf 16846225512) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 156134677839884) (lf 3342691) (lf 156134677839884) (lf 156134677839884)) (node (lf 532541) (lf 9371720687753653223440) (lf 532541) (lf 532541)) (node (lf 136354006221000) (lf 8855301941074556616748) (lf 136354006221000) (lf 136354006221000)) (node (lf 112434676557187077582389332) (lf 118756383326216) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 4630618117) (lf 136905641238745) (lf 135251071254566) (lf 4630618117)) (node (lf 57728185999369) (lf 12214362166) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909063) (lf 98967723868206) (lf 15503909063) (lf 15503909063)) (node (lf 7047258181) (lf 9372081013107238862932) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 1144006675268616232) (lf 3691421747) (lf 3691421747)) (node (lf 1827015) (lf 131955757547606) (lf 1827015) (lf 1827015)) (node (lf 136905372803273) (lf 1130493676490096662) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3422724115) (lf 3440961) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 1144031966183538774) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 9371729708147047514152) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735727) (lf 1130538758749208632) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12886196368) (lf 3457393) (lf 12886196368) (lf 12886196368)) (node (lf 4228243487) (lf 7379517363785671557136) (lf 4228243487) (lf 4228243487)) (node (lf 2056415) (lf 9298276000423524368428) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513108) (lf 8707836055084459556872) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1006706695) (lf 2072701) (lf 127556637229126) (lf 1006706695)) (node (lf 1044936279962452104) (lf 14362632278) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12101532535098123517960) (lf 116560312827956) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443547813) (lf 1130511267736879112) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 3326223) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864341) (lf 918841538044854318) (lf 64325255864341) (lf 64325255864341)) (node (lf 1974417) (lf 6715371534432717832222) (lf 1974417) (lf 1974417)) (node (lf 15906726059) (lf 1130504672546062372) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283269) (lf 3424585) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184567) (lf 98965710602256) (lf 136902151184567) (lf 136902151184567)) (node (lf 118211661586583) (lf 7822320299542938452008) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107241) (lf 1130534361642156102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88255274414894044227608610) (lf 3219847) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441187619047702584) (lf 9371900831738748370960) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369933) (lf 900818887963639860) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538391) (lf 101164599672846) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 11208351879) (lf 14093884496544365527102) (lf 9002902928456405270596) (lf 11208351879)) (node (lf 11068532857727317475340) (lf 16912449603) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 139650191573046) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 10403020812) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448981879698046982) (lf 3408159) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1098977826827436180) (lf 1144021519950659638) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16309182611) (lf 7379508364282998194206) (lf 16309182611) (lf 16309182611)) (node (lf 132507057873069) (lf 972868789379727398) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488019) (lf 3277145) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007679) (lf 9297870661063897497616) (lf 1007679) (lf 1007679)) (node (lf 66526426882121) (lf 1144006672785342504) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880243) (lf 1130538762775740532) (lf 16577880243) (lf 16577880243))) (node (node (lf 8412526040113556504708) (lf 9663963152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 10603986974) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 9150548930943806783542) (lf 14967038111) (lf 14967038111)) (node (lf 9372063017957968232630) (lf 118757322850326) (lf 9372063017957968232630) (lf 9372063017957968232630)))))) (node (node (node (node (node (lf 90119) (lf 66528440393833) (lf 7969741127546529169444) (lf 90119)) (node (lf 88859811120685952419553314) (lf 756694357259911184) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 94569274638376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 9298239977124063477814) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7305658333200028598407) (lf 17114833145) (lf 9076897081329353392216) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 17047249022) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 12885688384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 1130531059214909452) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671497359) (lf 3260709) (lf 10671497359) (lf 10671497359)) (node (lf 65424767508519) (lf 1144021520621748288) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972254741) (lf 7822320294045380313118) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104396091597) (lf 1130537658029604902) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782210711) (lf 3408225) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564827) (lf 7822176171160722800656) (lf 1564827) (lf 1564827)) (node (lf 103972048137830297584173128) (lf 783720899605282860) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528306159669) (lf 90169080578056) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 1597579) (lf 136905775554777) (lf 8560172045895129923620) (lf 1597579)) (node (lf 8486322024707295297670) (lf 11543085091) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 100067101294636) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892547) (lf 9298113888429124780108) (lf 1892547) (lf 1892547))) (node (node (lf 756683911430455428) (lf 3187075) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218744414351) (lf 900812295390167080) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480325) (lf 131955086458956) (lf 15906480325) (lf 15906480325)) (node (lf 108807751488355205487591464) (lf 16845537300) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9731956877) (lf 3424565) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418983) (lf 1144026463994478659) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 7822194198753371848744) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856897071) (lf 16375832692) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302559) (lf 3309929) (lf 1302559) (lf 1302559)) (node (lf 499757) (lf 9150368766067990708240) (lf 499757) (lf 499757)) (node (lf 778315) (lf 918828888426643500) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 7305739390291907379208) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000343173) (lf 16711884985) (lf 107764488110136) (lf 10000343173)) (node (lf 128105521160359) (lf 13423108168) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 116559910174766) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 9298276037806919712880) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167489035) (lf 3522823) (lf 5167489035) (lf 5167489035)) (node (lf 12282405043) (lf 819749701120606252) (lf 12282405043) (lf 12282405043)) (node (lf 1958031) (lf 16643981408) (lf 1958031) (lf 1958031)) (node (lf 9150666052579048063144) (lf 1130511268676403222) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12013723795) (lf 3178821) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 139651063988320) (lf 66524279136297) (lf 66524279136297)) (node (lf 103366625961301253300994070) (lf 7822230227550390878248) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114718439) (lf 1044942876092203076) (lf 17114718439) (lf 17114718439))) (node (node (lf 1573008) (lf 3277173) (lf 1573008) (lf 1573008)) (node (lf 12953575583) (lf 8855301925681393827856) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 9297978763947629002798) (lf 2056395) (lf 2056395)) (node (lf 9298276040562678857908) (lf 118756651761676) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 2617368583) (lf 14020088513050138345532) (lf 130857453863016) (lf 2617368583)) (node (lf 11611234443) (lf 786499) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 138550545711156) (lf 14564270279) (lf 14564270279)) (node (lf 7986815079) (lf 1130522262853320712) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046280383705464964) (lf 3277077) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 954862087988478004) (lf 101716973740181) (lf 101716973740181)) (node (lf 131955087179920) (lf 9150341752166807830558) (lf 131955087179920) (lf 131955087179920)) (node (lf 68726792478797) (lf 972867689868099620) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 116560313360516) (lf 3391821) (lf 116560313360516) (lf 116560313360516)) (node (lf 136902151184553) (lf 116557896908816) (lf 136902151184553) (lf 136902151184553)) (node (lf 8191327264458147414166) (lf 9298059825442386935848) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175177961) (lf 1130533263338471512) (lf 16175177961) (lf 16175177961))) (node (node (lf 125905692598437) (lf 3473789) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581247) (lf 9372080975723843518480) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 7822338320538517733428) (lf 16980353229) (lf 16980353229)) (node (lf 136905775440055) (lf 134149948997646) (lf 136905775440055) (lf 136905775440055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 66528440295481) (lf 108862657576996) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 900827137522073616) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377215173) (lf 105564391079976) (lf 125908377215173) (lf 125908377215173)) (node (lf 193520556802136) (lf 9150539933640156676168) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 40134926016521) (lf 17114800321) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062944631225090188) (lf 878307491057238046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679563) (lf 139650862661696) (lf 1679563) (lf 1679563)) (node (lf 1908841) (lf 10403037198) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 3211559) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 963880284506996808) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 9298077834343338311710) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104127590573) (lf 13154607172) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870386419851410) (lf 3514795) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056371) (lf 6420241635954756255760) (lf 2056371) (lf 2056371)) (node (lf 12691900407449987481672) (lf 7822230229749414133804) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 68727597867093) (lf 91268592222216) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1089541) (lf 16712130745) (lf 101166210285606) (lf 1089541)) (node (lf 57727112241189) (lf 11678277678) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736542807803314182) (lf 116559775957036) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925283) (lf 9150548947436481200212) (lf 1925283) (lf 1925283))) (node (node (lf 900812294115631238) (lf 3260675) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 855780147877691534) (lf 954870334661230632) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15906480269) (lf 117661971955796) (lf 15906480269) (lf 15906480269)) (node (lf 136904835915945) (lf 1130512368053829652) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1187983) (lf 3277113) (lf 1187983) (lf 1187983)) (node (lf 135801968320663) (lf 116561319559252) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834406084) (lf 6641611585233067819048) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 110621361578709332567834670) (lf 1130511270958104632) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1288081174635470862) (lf 3244397) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362592311) (lf 7084360451406527102992) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 8855401020266358947884) (lf 1827037) (lf 1827037)) (node (lf 136905641205973) (lf 7969876220142187741192) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11074117765) (lf 1024123) (lf 130854232637496) (lf 11074117765)) (node (lf 128104447385737) (lf 13691543628) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964745) (lf 136351119769646) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 1130485978969063432) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 3293449) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308953267) (lf 94568939520044) (lf 16308953267) (lf 16308953267)) (node (lf 16040648847) (lf 138554572243056) (lf 16040648847) (lf 16040648847)) (node (lf 9150666052578913616040) (lf 1130533258909286422) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 1144046259834699888) (lf 66524816023593) (lf 66524816023593)) (node (lf 119311441748119) (lf 9297969753449839362088) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372026984762366017710) (lf 1130537660042870852) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 417827) (lf 3252619) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 9150485859658302554128) (lf 17114325175) (lf 17114325175)) (node (lf 6510321749) (lf 1144009971320225838) (lf 6510321749) (lf 6510321749)) (node (lf 66528440148023) (lf 81373390077966) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 4765048839) (lf 1139548161054703836) (lf 9002902921859335503928) (lf 4765048839)) (node (lf 15771984011) (lf 16107044931) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125705) (lf 112162400469046) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927751) (lf 1130534357481406472) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 3375389) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 1135014320561684532) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151123) (lf 7379472335485979164702) (lf 5839151123) (lf 5839151123)) (node (lf 68727060930637) (lf 11141341222) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 30238650327047) (lf 3391829) (lf 30238650327047) (lf 30238650327047)) (node (lf 1116998273120764072) (lf 136349106503696) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 9076798001593970114710) (lf 9371864816135868874792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1990771) (lf 1130533264412213352) (lf 1990771) (lf 1990771))) (node (node (lf 125906229502117) (lf 3383707) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 98966650126366) (lf 581699) (lf 581699)) (node (lf 8523620447) (lf 9150666023434607001652) (lf 8523620447) (lf 8523620447)) (node (lf 135805995245751) (lf 91269397528596) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1335429) (lf 66528305946681) (lf 130852890460196) (lf 1335429)) (node (lf 127005875314855) (lf 1080971122617221136) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 117659019165736) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 9298122893429356281928) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205152082650513412) (lf 16980517057) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049810471) (lf 1135014319085289502) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663115) (lf 13422559304) (lf 1663115) (lf 1663115)) (node (lf 57731139051561) (lf 1130533258372415502) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11745353871) (lf 3326247) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 954875276826345507) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 1116979577060327454) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298240007368016167084) (lf 14496784472) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1302683) (lf 3228003) (lf 1302683) (lf 1302683)) (node (lf 1126004372394033306) (lf 8855211853688846254096) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 136903762026697) (lf 7379517379178834346028) (lf 136903762026697) (lf 136903762026697)) (node (lf 68727329300565) (lf 101164197019656) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630585349) (lf 16712114409) (lf 127554489745446) (lf 4630585349)) (node (lf 31338833158153) (lf 13087703092) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 136350985551916) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 1117009263874277460) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3326211) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 1080956280485314600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1663175) (lf 138552693194836) (lf 1663175) (lf 1663175)) (node (lf 136904835899593) (lf 1130533258775068692) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 9076626847213796245654) (lf 1117010368419266646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 783718700582027304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194343) (lf 1130533261190987832) (lf 16175194343) (lf 16175194343))) (node (node (lf 14966579343) (lf 3285391) (lf 14966579343) (lf 14966579343)) (node (lf 4228309039) (lf 8855247882485865283600) (lf 4228309039) (lf 4228309039)) (node (lf 1810587) (lf 9150666019036560490540) (lf 1810587) (lf 1810587)) (node (lf 139104664461493) (lf 8707754990291166740488) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221798021) (lf 2089211) (lf 118760409858116) (lf 13221798021)) (node (lf 1044928033423917192) (lf 14227767363) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 105565196386356) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 16845438984) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 3211535) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 1135014320024813612) (lf 64324987412517) (lf 64324987412517)) (node (lf 1679505) (lf 139654889193596) (lf 1679505) (lf 1679505)) (node (lf 109412288176133265261412394) (lf 11007123492) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5704687637) (lf 3260743) (lf 5704687637) (lf 5704687637)) (node (lf 101717107974313) (lf 92368640737296) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441649815) (lf 9150404808059149271080) (lf 119311441649815) (lf 119311441649815)) (node (lf 202317723713644) (lf 1044943975603830854) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1466531) (lf 3449251) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 9298077826646756917264) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 7527172400960118521908) (lf 6241820749) (lf 6241820749)) (node (lf 69826975162423) (lf 7305649321597894688782) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 11208302727) (lf 14093884496544902529118) (lf 7969885260326791331908) (lf 11208302727)) (node (lf 59926403915789) (lf 16644595832) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490495625) (lf 131953610063926) (lf 13490495625) (lf 13490495625)) (node (lf 6912794663) (lf 698139315498287116) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750411) (lf 3490077) (lf 25840603750411) (lf 25840603750411)) (node (lf 828761849185206420) (lf 963877534855512118) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295916691) (lf 9297933719155262193694) (lf 14295916691) (lf 14295916691)) (node (lf 68726792233005) (lf 1130511269750145062) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10256777031044682629126) (lf 3424599) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1007677) (lf 6715326490739862650896) (lf 1007677) (lf 1007677)) (node (lf 66526426882133) (lf 9298122875837170237480) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443662547) (lf 1130537662727225452) (lf 16443662547) (lf 16443662547))) (node (node (lf 8412526040113757855906) (lf 3506559) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 112160789856286) (lf 1630403) (lf 1630403)) (node (lf 8523603999) (lf 9150485880549023481910) (lf 8523603999) (lf 8523603999)) (node (lf 135805189939383) (lf 91269531746326) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1335431) (lf 13872496543862660726840) (lf 7305739405685070168100) (lf 1335431)) (node (lf 6715398561535624495238) (lf 1144021517400522768) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412634141899923931268) (lf 138549740404776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 9298239987019668127816) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111943) (lf 139654890127552) (lf 110512261111943) (lf 110512261111943)) (node (lf 11142328850567594852390) (lf 810740302842593320) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12249052438445024641036) (lf 139651399532616) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 108807751488355205487820872) (lf 1130493676355878932) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 149534722342924) (lf 3522861) (lf 149534722342924) (lf 149534722342924)) (node (lf 101717107859607) (lf 112163273048140) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510599237781) (lf 9372080983420424912926) (lf 121510599237781) (lf 121510599237781)) (node (lf 1957999) (lf 15838961772) (lf 1957999) (lf 1957999))) (node (node (lf 156136825323532) (lf 3178857) (lf 156136825323532) (lf 156136825323532)) (node (lf 8389140541) (lf 6641611572038928285712) (lf 8389140541) (lf 8389140541)) (node (lf 136354006204616) (lf 9371810775139363586092) (lf 136354006204616) (lf 136354006204616)) (node (lf 112434528969722038816768052) (lf 127552476479496) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 2483200005) (lf 136905641238713) (lf 7231952430489609371686) (lf 2483200005)) (node (lf 101716168335525) (lf 13087719478) (lf 101716168335525) (lf 101716168335525)) (node (lf 14430036103) (lf 100067235512366) (lf 14430036103) (lf 14430036103)) (node (lf 7047258149) (lf 1080981565830070358) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717953587) (lf 783720904101576748) (lf 7717953587) (lf 7717953587)) (node (lf 1958087) (lf 136353804124246) (lf 1958087) (lf 1958087)) (node (lf 136905372803241) (lf 1130494776001740822) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5570224147) (lf 3473729) (lf 5570224147) (lf 5570224147)) (node (lf 35737953558581) (lf 131948912312355) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 6715425583125804515368) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194287) (lf 891820488761327684) (lf 16175194287) (lf 16175194287))) (node (node (lf 1294480) (lf 3482023) (lf 1294480) (lf 1294480)) (node (lf 8523341871) (lf 7822239221555506102288) (lf 8523341871) (lf 8523341871)) (node (lf 1826971) (lf 9372062976718496792620) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513076) (lf 9002983960264349253640) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1543577607) (lf 68727329366109) (lf 127557845188696) (lf 1543577607)) (node (lf 1400875) (lf 14362001475) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 117659824472116) (lf 13490512069) (lf 13490512069)) (node (lf 15369543845) (lf 891797947497889800) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 3408145) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987297813) (lf 107214061436974) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174915785) (lf 7379454321087469649950) (lf 16174915785) (lf 16174915785)) (node (lf 9224444023324234301610) (lf 882795697320525860) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 98966046916740) (lf 3457353) (lf 98966046916740) (lf 98966046916740)) (node (lf 136901614297257) (lf 100065222246416) (lf 136901614297257) (lf 136901614297257)) (node (lf 135804116164759) (lf 7896107275837910876200) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175194349) (lf 1130537660177088582) (lf 16175194349) (lf 16175194349))) (node (node (lf 88255274378863047984037892) (lf 3375485) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 9150666003643397701648) (lf 175926223028284) (lf 175926223028284)) (node (lf 761933) (lf 8855337974269622157364) (lf 761933) (lf 761933)) (node (lf 136905775538359) (lf 107761669537806) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 13355835527) (lf 17114783983) (lf 9076689904751377694788) (lf 13355835527)) (node (lf 11068532865973856059404) (lf 16913031292) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638143177) (lf 109964048269376) (lf 15638143177) (lf 15638143177)) (node (lf 15638257831) (lf 16845471756) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 3440927) (lf 87420906365067) (lf 87420906365067)) (node (lf 1098979476296204436) (lf 900827140743299136) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8929188018558074372242) (lf 7527082316872943042590) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127639725) (lf 1130522264866586662) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171532435) (lf 3359067) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 6346436645261274316816) (lf 417835) (lf 417835)) (node (lf 53332287332425) (lf 9298239969427482083368) (lf 53332287332425) (lf 53332287332425)) (node (lf 16309182643) (lf 7305541231908302716936) (lf 16309182643) (lf 16309182643))) (node (node (lf 1368103) (lf 10939924496) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 131951999451166) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 9298122883533751631926) (lf 2089183) (lf 2089183)) (node (lf 9150697582724241866934) (lf 127553416003606) (lf 9150697582724241866934) (lf 9150697582724241866934)))))))
set_option maxRecDepth 524288 in
private def p39123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7c12382249fc318fc0ef490b87ee3f92155c555088502360468ff88297145c29385ca811b0184031890b2066242c031805d1fc2016c08d81b1220a242c0a5808b011a018c7898f1505560cae1958325072d441605d82a702310aae606912903620a9c155820f220a31b2309c7db0c261a92485c90b00c20174890400d801a000488f513d859e0e5a89dc3f708d219f42215139858e0cca899c05502c93fa61cf83de92fb22640e248b1916225f42c54fdf82820642442c8571109242e34583f70296023408d805d00b613044858fdf08be110c89c8c6c92170174260868b07ee022c046805b226644241978fe92276242c221513b823644e60c381bea2670174046808b0d1613041fb805b2266110c269890b1fd20cbc0a580cd18dd44ce046808b029610d4636820f182124be4db892e8297052c7fcc05f00c601747fc512387ea44ca0a5c06100c6052c8919032a26f0fd40e88057005944d627985caa247052c180811b00c601748918fe100b644a2899c42309a61082891c14b00c601747f0814b0602018c02d81b1054e0aac7898f1522160e5a0a5c06100ba016c0a583012245052e030805d02964482898c5e30b95052e02d868b0296023402e84c107ee03047ef8e911d1e117c22184b7097a15742e584a519223f440678c2b225f099414450e98012000487448e593ba23924e4c731133e26c64ed89b0916b22d44e4512d896e12f4893c55d0b953fee89289a09fa3197c02b841e82970c0402f80630296449c7fd805f00c2017402d91091fa144ae4c1894ca24f052c180811b00c6017402d9129224e3f82894c1b10316008c08c51278602052c02d805d00c2448a7e8c4c11fa143a60ac90e90b1544964ee8904a2474424890c4c11fb5052e0a58fe69fff1dd43ff4fe78236071a7f2c55708ce110a7e7c5071925242e006800b0002119c2348fe31fca18f43338fff101a033c35289a1115624144a481df080e3f5428085070a0a3f3c7f3814100a60bd40b248b99172242a05fc19b017d447e31e86a521c6101a879c9b712f923ee87988fa8297046c0a581bea23b0bac32e87790f89446e0f2802ca00313048004cff99fe23ea883c71f056944160c9910b086a3c541cb48c591f6231487bc9850c15439632c87189ff33fec2608fd28297022c04680c10196052c42880cd1ff230ac6488c11192e099486285d50bde434462c86e10e260e8c87b8c9ca00312fc15a414b8116032c0cb83c502960234060805f00c203347fc8c9f185632446088c9710ae099486285d521a20e5c62c86e10e161c4c15d83a319323274427886713be278446288bb1252261c4dd831d0c1a3ffc3ad4ff9878a018c02e8ff91fc2134c25f911518593ffe406866721c93fe602f806100c601740d88ffb1fee119c23482ad220e3ffc800910510320fa47fc511990ae089c34286891109443e3448224a21b074c113510b828e062a837c4a70519070e0a0818a8297052c08d910d038534363a68d05822e0ad267fc9ef130933c60f282888297016c031808d01960ee41db910d17da0ee41dd83ad06020304066910b10ae17fc3a6888b111e0fa44428cf104ca434415a82b10512074c3448659044a4314887839702961df46828d0d1a1e33fc3ff87bf0f220d0421a906ea21f1304789414b891e099415881d3029533c667784d319e1443604683b7221a0334887510d80b60174031805f011a032c1dd83ad019a442c42b86030e9a045c4428fd3221a3f8288bc117222b099415a51138bc614c2888d0f50c15052e13290d1072e12ac2e5877f02960b4a887cc4509a6310a886c2b50ac60fdc343844304ca134c616510b993e134c656510983a61a2c11351079ffa06c47f151058cca4392881ccd506ce3082473c9b711cd26be4e789aea2031dd43de50e9a1d2239287fc9dd129143f63458224a1f726144bac9ef12e943e647889869237278c48d50f78c16219c87ad099130d43ce4f789de92ef22f44bb50f1929a260c48450ef8bce12d2876c58b21d72524874c9dd12f5439e49389d711e5439600680010c7a101435290e3929227744d050e18d36419a86fc791074a219286ec6d90e2d26e64dc8756a1b7099415850d98cf61b12367c6190ff51b3636686190d9d27b646089e8937b030437090d0937327b44f789b8917f22fc4de50b9874e42e286bd09113bd435684c90cb8746432a869c1d503ae0e5a868c2650519433e42a871310dd433634d8758a153213c85450cb909e17843c88864a1570ebc85550c9927623c64f188f0a18f42bc1ed50c583c60a22507c3f907f6172a506ca0f141a00b2861c57709d6143a860c4eb0a9142fe17290b2a17b053c3c18532a1771bc413f50b98bc242de3788866a16b0b1c859c265072d42c62f081a0a15f426449d50ad8f9e42ae15e8316a153178443250a78cb61082852c9db1219264e4fc894387b6230e4618942914f229c4c98616a1470a8c850c9f5124726fc491492193de248284fc141005942762798532a1371d5c43389bb2133278c4f05097927242564f788faa12727dc480c98f120142464f789eca11f0304146508d87be23de4f689ef1271237e1ce83df019625040d188c1918223da1f1c0cb0346047c47889e311bd0f861f1837107c1422e2ea839d0341183e2f883b30359183630785a10c19422636f83910b95) (ReplayFast.packedGroup 6 0x15842ad51e58106479228ac5150b95133626685caa5230fdc04185630885476603591d8a4eb178c29946758462018433a880b24e944fe2f7913ea51f15fc65a49dd87860cd24d6c9dd13594a3624785caa517191c285879e921b08c4183890d01354a2602580ac91ab276c46a49b5939e26d28ebc06302760c442a191d7245d4a1e02380aca45b194491649cb922e1e7c49b89caa50b06c40c65283809602a2916c523245924c64f78931070123ae47589b711994a0635c8634a4ff141c0208158a4fb1dd43fc527b8c9a1b643ae871892a300cc4a85279808e02a293bc1d321f949d604d87710fb6265448b52738fd20cda29cc047014d14d629a85b10a71499e037926688430fd4210495591b2255291ec5c10b7615924a4c94913ba01bc91e5271808a04c4053526f808a04c4054523f88fa48fa936c305041549ae2e08564a4af0fd40289256a4d30a4c39842e785ce0e5a933d2252436026e0e5809aa4cb252428389dd12f6163a931c6d10df149863be87faa4bf04ec0bc51e58cfa0fdc23691e4a4bb189c314802ca437486c4ac525b8ce610ba92cc3f70c9a014423192578962107a92ac05f012d156e2ad85caa4a717e42e5495192a241d2155c3f70cf611b415552518cde10ba927c04d01c949364ee8949241145a68b48916a497018c217524980c64892923c5ff11090c9e193832d072d49163089172a487118c3644995926e274a4a6c9dd132a185a112c1d3044922d645a894c939b276c4e652418cfa118c91fc6510d9548f64a99074a30f072c030809b8cea461a04cc0990002026a91dc321044948e61f68037080d48b61fa922ca46f1dd491ac8690f7948ce1368396a2ef45dc4a45231806e4822916c055245948be0e5867704153f9633f8fe4a45b11e4210522b87de072c33b820b08620c0429d87fea453256490d8208a44f0134076522587de19cc29e8430a447150c3b887daa3bb0c1440a82dd121a4772910d207012d25464a889db1192025a90fc2591821487687f8952a437260c48a5219a362251a90bc68110fe466490ac62b0e9d101601b84048aa718e4352454f8aa6153c2e55213a41a1a92908c6a5241f10bc906d161133d482e38b862b0f7948261f686470a0a101a903c8d122d324dc4ad842e885b0fbc216456d87ee11948b4456b8ad616e42b6520589e615a2901c7750cb618d2900c507080d47fe2cf84350b3511ee32d852108f5429e1fa90a6a3fb00dc04b51fb809a46428fcc31123b947de29f8c94a3eb19cc2a18430a3e7471c03191f1934e47be04b88cf9306233a8f6c07501590ce6343807908850cde19b8383067147ae327883d0d9547a6327883f0d9545560e49154a3bb072c8ee51e7809201e4056418f8322063c00a8107015123664e788d8a3cb155c22151e3802a00440c551e1802206328efc1cb046208248bd8096a3bb19ac035820aa3b71dd441487fea3b3072c09d83050416475e0bc891323ab26dc47551d390a217bc1e0887b23a3424c0d651cf8bf210d42b250fd810a43f28e6c5fd0ad1064e23a86510d89063e0c9801d031d1c761a4871c8f8f074402781f48f830ecc2f891488e3b31941a78c568e3705040af461d8f8e18743e0461b8e3a186c38d51cb909e1774067914d0dee09fc8e4c9e7123b26fc48e491f928a247a8e3c6690d49471632f81fc8a3314642e551c3816e038a8e0c7750cb61efa8dfc17d028e0bf41b451bd87960cc28ddc633005946e60a0818ca36f18648dac61b0e9d46ce49b89a8a363276c4a8842e83bf072401d827703bd46be0a08164a35b02dc08c40e7816e039a8d5c85710aa22728d4d0d3072e1df416948018eea1f0a3fec7fd0c4a20028d3c1d3044f1a2411351a5878a44528d1c9f9126b0e044a28934a34313ec2fe8564a33f0c5c8cec9f31257275c495519b8f9e1f2c63e51998d0221fc3fd519785160a4413380e4a32b1fec3fc832f0acd464e1918566a32302dc072518f833603928c6c4f50f01462e4a989c593ba27128c4c1d504ce00b28b9c06322e5461e183820aa10f007c31a50758cee10be1f7842ea0e741d440a881320e541d683a8819210d46161f7806f0861460e48389c7936e271a8c0c2c7072d45fe02a8160a2fb074c3428634a2f742944645179a2f22ee43c78bb2a2f31e443ca8bda920b0254482917793ba232a8bad0a5133d45ce1f7842f22e302548b7c95113b623228b6c265055d45ae79d82d91d7125c64eb8970a137213c84d447b87ea11ec8b4c04b08411dee31a88590ef6172a4f0c6790d8d22ee4f088bb22cf261c30449d5873a0f7245ec8bd13a945961f68404a2c70fbc215516193b625428afc3071aa545760e481de90c7213c431515b80ea02a28acc84f074a218a8abc8590eee172a8aac2d90c7e00fc0f0492d8c7a114c352490d86a624344ed892ca2a7099405d811881db05040b040e981d2004c0765149a292182285bc37d06e242da7f4c3b11fd145463da87a50c69453e42887cb10ed45361d486f710cd452e305914987be451e4c6898f128145162e7857f0c09450e2ee86ef2135059e30485090341058e0b1801502cd02c60e880490cba0bc412581fa815f02c400880aea283015420e48ab89f613042b348a9801e22ac454513f8c1621f4890d0911309447e1e98884a20b194420d4ff98ca6090c3644fe583a6)) (q (ReplayFast.packedGroup 6 0x4b6a99dc04901514ce60248290a66f192c8ae90f1080d4cd632f81faa667197c0fc5331a53614fc997c8b112ad4ae609d80b500720fbc95c929aa65b17e42b2532b8092029a994c07301514c9e335823504114c960308235253d4c8e451889b07ca2212980c04126014c86345810904454c7e156931d8d0a44328cac2ad23294c6e1e683348a2b147c28a531985aa058a97dd2fb22c54a6e036929a9fff1a241978ffe92ab255421653178c1224944c35315858e0bda989c68904454c46167918ca61f09b431a530d891e125c07252118cd218f4908530b8c461c52984c60103714c1e871869ea60b1ecc29753038cf219343ae86c6a603141c20152ff8c9e19ec41286c6a5fb0f3c1cb52fba1e6255a97ad2250a7a4bd297cc075014d4bde32b8422a5eb255c879858ca4db01ac93642f385e614ba932d26512d94b1e41792c6a5e715ec5b452f18eea208c95252efa2c241d2976c15b02994bae31d88150d494ba63238406a5cf148c21052e5a022150480d52e38c020f340dc52d7a5ae03ea970c04b0ca2107a96fc2c705f14b7633d88330d95480e1829202a5b71d8436252d9849201dc05551bfa37e402a96bc8d911591aa612486c88d4f1aa430886a6a5ab02d445452d1933e1a7a853c52d214d4b2e03c9142a58b180c0dc4493892602fa95ecee31dca172a957c83d0a6d4a86915863d0082268487f8406a46f15ec64a522b8c7a1a8a914c6830885480e83a921b245d47de421859ca3eb193436251cba39641d28f9c6b9106220f43c08634a3bf0c0440151cb92b6245c10451bfa02608cc80151958d0a088a8a7c8e7001d45363458442a28719f42215129904648da88cc06f2455437e0a091be82cf17540b350bb941e4aba85cc6892329063e03d818ea16f01848ef50ab88a247ca844c84f22850f8e1d383e29fc319ac95e45298d0214a24f7c66f24512436030890c93c7113c8fb49db8752472a4ebc07b2251274e0e9911893a3216c84449cf875242ea4dfc3f525a126de04092c4935711349504675860e19d24cec3f52405266e1f791f48e3b0f5c38e499983923f824cbc84f2299263e2e990b6931b17cc8a741dd839207720f0c1c903c110061f6840088070fb4201440987da10224c1c33f215508360e5820c88630fbc218420983960822103c1cb040d21e6428887890f7214443d487790a221da4c0c84f217125fe42790de90cb213c432443387de10ca433c84f10cd21f6428887c92db114c96549459046274a038c94500e123e64a288f891c72514471496b931e263249bc98f12d522de49b88b691bb24dc46e48d1926e2342457c983115d22ce4c188b292b3260c4ac48db9306236a4b4c9bf12d1257e4df895e91c326fc470495d93ae2572493c9d7124d24964f189248703278c1c0496793c6259a36bc9ef0dad16b64f785ac925327bc49442c5936e0b124b2c9b713a1231e4e788c6914b276c45246d793561b5a30bc99d0c2d258e4cd861692c3266430b4933932e185a2d6c97f0b5924964c085ac89e325b4278448d92ca1232463c961091922be4b1848c870324cc1c042c5924a0b12038c8c700e1003e457800e915b22b400748a5914a003a459c8b3001d22de45b800ea41721a432a920aa4a301a492852d380ea49c2917c06f245d49262279248a38b07448e2518d90b246320efc64503bd41d60379074a2ab08e48aa514187ea4502882c3f52209242e041890a9ff319fc7fc414d833205323c0c8590f0109c60ea82708447074c111422183a608820fec1d103f907ee0e881fa83ef07440fb41f983a207e210fc1d3043d10761fa841c88470fd421146df90b61b7a221c3f708850b4e0eb82d289ff0fec27f41f583a207d20dcc197037121be42a886ea1530eac854441f87ea107a20dc3f50835443e040910e8ac317fc2b052918d0e4a427f2c0811fc9442604291089fa30fd47e850cf8bce433a968c4a9083d484e1c58385066510ae33483ef242610aa8eec45323b94aee45087ab113d082e33581cb2576082a967c7530d3d48062299200a59b02d407d52cb808248028fcc667257647e219cc46f07ee155419c52578cae495a85ac3cb21694b160a092c4a59301dc122923a922f24dc48b52c790fe1ff2936c23324d94b161978190a5870fa40e248ed8ee2150c18888eca54b1a049525175a2ea1a8a960c68110fe14a28b4c66922d14afe36c8634a3bb010449690e32401265611991dc91db05e43ed899511d94af6119880f01364aee8ba86a4a21f074c197910ea57322a44a94fff904e3ffa95bc5c10add4ad62fc8568a477074c91d52b3908e1672958c98712df278c4b752378cb648dc434850123820b540ac520187da18f490043d9a1920f6294dc3ef2535476e344832123b54abe8ab85cb029213fa294d2150ff1146629485188c27199c30952ad83960a6c104440787da101a955c1cb041549b60e5866b24d94aa618087daa453072c928829b24514a9e3349206a54b21fc3fc52a3823a0252113c08103a60cbc11349d38caa48da4d4c669085d184e4d489d30c254a8631d8813238d4a560e99294a53f00cc04b529d821e00b294dc53f08614a66290859ea1fb074c19090fca52f0fa41b7440587da18f42025295863e43f205cc0b90b954a4e334920ea4771a2491d51b38db6172a88fd1b311a115863a6911e8ab7) (q (ReplayFast.packedGroup 6 0x4dce02f925e959b066c0cb94869597126c6164ac18cfe088a55fc555066928265608a0895130fdc2684a0994120e4414685c903320e1c2db819b032e3c7c73e8f231dae2b2c13b84b507ea00b40e982b11dde2afc14d8e8f09ae0462504c391051a17240cc85b703363c7c73e8ac11dae09dc56584b507ea00b40e98eef159a08a425f81df1e26240c33b806f214a08240cb8a89098e135c74780f514112b360e98eef0c52188454e822f1e361d8c9b94acb9dae09dc0cc819b1596126c78783f5005a074c3108eef083e11dc23a8e5504ae08b454e4ac19cfa3c7c1c8828d0b9206642db819b03a244dca46802d096a3c3c11483f70936190c01e8f13159a032c508948f16124594052894f1caa2344560548f8892112c78d824f1ca952360cc819b03f2074430f802c959706640cd8acb159a00b2a45c44b22e552261499487825a0462560c06301292afe0cc819b15822afc016532f8a7a4cbc912548581aa068aa41c3fb07ee159aa40c6570caa14baa3fc5fd0fd2061c2b4547d875e0c4ca3dc3dd125624f2a3cc1d503a60abaa3bc15d0f6614d2a3ac17f030a00b2a39c5ef10a2175449254718ad615bc279859ea8df13cc2c885308e0709ac15a46fb8e061bec31a546d8f4e1edc31a546b8bde4efca34d1210c11519e31286190f8551962ea9456a77f0eec9df54638baa515c87c8608a8c31754a2b945fa1f2182aa2ec60d023e238e4718990a8b706bc140ccff0c1109f6140837504f951668489095078250d40d7871f01de134295bc5f9256e13428e9c4f30bf210d42c891cf0ace1f240b491d2a8af0e9c06581a2a8ab0f1c1ea88a0a8a7123c25a5451841e0acaa27c68f109551362fc843f09a10ade3a682b3856e0e14159544b82121cfc15a54498fc215824cbc5d11176265aa23c20f066d51163e48332924f484c15842e18f220ea4378886313ca279c493891d05c1510e3c887951c2151063448220a87f174c4bf49db84c2276aa1ec4fb029950ee03e821ea8734a448a68332a83b50744f254378e5250d61e085f710f950ce34d8820a863125c05f53e3829e4f8a90ac625242950be2ee8866a34721443e682bd234621eaa16c21104360daaa15c31f0102070a883c0ef220d07de32c81f685c3076c13d837f05c150a639488788547248415154278b9e160430253bf8bde4efaa12c26104fd508e2ee8996a8430844016541f8dc221baa0ec9710a1d040624b8101017d506e10d91bca83322cc4b146fd8e0a1bf431a53f38be64fcaa0bc3b510f550564f593c8a8270e943cd8864a7b326e43ab85a727b226eaa05c0dd2815503e13281090e9a503aa08c265281f0f4c15a43db86920f6aa06c72910f9502e06c802ca813078c1295407858e0beaa02c69b2099500e10a8330a80317dc9e04937a15e219a24ec937093946768ce887aa7ff1a6c40f53fd83fe0c5247fc92b11fd4fee3428220a7f3424443e53f789ee05329fac22d206d25ce47c897293b3230c4ec53f38f9621ea9f8c2890cb207ea9f7c69b0eb54fb61d585e10dc2219a9f5c1e327ce4fa6434828aa7cf078c17c53e589e6159a9f1c78305f54f861008314a7bf0d1c82653dd80fa00b29edc109234926e64dc887ca7b3259c25053d78af618329eac3c110f6424c0d753d3a2ae1f0a9e8c6e105194f3e4f8909912fd4f361c5828aa79717643c78864a7931e3c85453c7a1ae21929e2c3c50569144e28985caa7871f6443d53c187764efe3e6887aa7770af4498449fa776127a0d2c15703494ef608282b4a77725a447a4937926e27a29dcc9e712d212829dbc3fd09394ed614482690e294e9602993a4a76719543df862b0e294ec602981f4a75f05a43e48334a75b083c15753ab8ca607da8b7c061089e19dc04b916f086143b6283804121da101a965c4712595490e3289242a1e3010c9bb90f12411427e03d909ea753051401653a7a3021f0a98fc07d263d4e960a2815ea7134e2404b52018ec61b228bbc033253e45dc90052e98a164ba29d1c65f08e613328cac07d23294e86335881912594e7e88f86a4a68300cc22a9340a73b013c0fc53878cbe4e1a9cdc3970ef31de41695399844642d4112539781020c7c11253959212233c04852e780a6197417a81fa88c3118497353938cbe015c2115391806245ca9c7c271072d4a8e018805d25454e360a082ef02c94e2e11f9294a713023404c538780ae10822a8c4b70a9715442a585caa70b0a6c993538388be13329c0c2ef02bd46c68d88902a14f194423a84cc937f015485344cd80a226fa265c4cb09994dfe09391c2a6fb0bbc0fd537785b64dda9bdc64f106e1b129bcc64b22c945ee3388031023a45ea9bbc64903c14dd6225842ea6e711d4364537189221b7a9b7c2c7066945ee14d809522f608229b6c84908fe1b329b5c67d109211b4365536988c6107a9b3c68b04454d8e018811d26c54d96469842ea6c7017492888d3a2de024a452c48126bd035e45288d301ad4d8609580aea6bf04dc057535d860a30329adc48124dd4d6602082d903c101ae035830525554d5e03b9355826e02a29a9c65d03f54d4609b9278a69f010c22481e11ff6471a9a6c2c707960cd29a5c5af0ad14d2603b80aca68f194c0fc534589e6494a9a1c0430c964d0416c894f117207829a0c507080d4cfe23580a8a67b011405452db8cf2) (ReplayFast.packedGroup 6 0x8dc04b419587ee3c4c1fa8f0f1e2e111c01e8631032a120c72a8063140e201441b882b1e4e3cac282932e940f018c3638229049a090c7858eef0ede499c4648f2b214a458488c476f8462025a0cac4470d921b147fc8229049e3bbc72a806f216e025a01dc40908f20aac01d8acb1e2d00ee73e81d11dae00ec1c882890c5e102423c82ab0c9a1dbc50386c10e32126422281d11dae11d42348f0f1e26192c0ca894722c9281e0e88391051218bc32687690e321b142538f0f0ae2074476b85b7071a17149bd88451e4e14bc78582f90a0a0b6c573476f881211e4155864d140e39545048f1308e21dba504c40908f20aac3268a09088a1dba504c571140e395473e81d11dae00ec0e98eef081211e4155864d032a251c504822b1e162ab478792091e4e120c8f44aad88f216dc2e2923f08fa20fc21092870a6528262418aa6832b074c777806f0cee074476b8199032e42948b0929b244a10c47608f2b0a76065419183011e1608ac9174a079cfa074476b81d31dde0e44144840908f20aac1168a9d14121aa606a80cb155a138450344798332066c92e4409855639f41c88387005e11e4787840904521aa472a8dc31e2e11549a086790cfe19f433d8eef05623c4c795806126d6234c92453419caa3c3c78b84550ed219340cb86c90d8e11a47898063216e024c980c11b037d42de22a88cb119243fc8b0923124923c9c4128f2a9b871aa472a8409055608a4326876908fe4db43648f0b0cfe08c477746a9881208a423c82ab0d523c5c24287691b0b210c36646a99e1e011c75285b70b8a15c428385310ae219342df85c50ed2120c364867d0cf63c4c7958565088e14f4705440988f23c3c01782ab0c9a0e446e18f170d521d7436c86791b0a3954024804705123b5c75287190c96141c24c84090906253c36488b904a24d647854d858d5219e4155864d002e006436c86351b863c5c23c8f0f005e39f422a84bf1e264e2469ac06308aa232c46490ff22c248c49128f270eea3caa5c3c94f11a24e22566cec128563bba354c4791e1e370c78b86a91caa115401782ab1cfa0e443b48acd00a60a2476b864b2712232c87f923122ca3c9c24c88690c352b3623c8f0f1b863c5c3548e5508aa3c8c0178e7d07220e1c2db85c51d4a016429885072712232c87f934126021844566824d04863c2c77782b1216e522c14d8f1309823a3a566cd5d019a11a45c38f13025e4d8c74746a99b863c5c23c8f0f0556193473e83910b6e1714024804705123a9429885070ed2120c566867f0d512b367918391070e3bbc1588acd1d1e0a6c69a8d850142032c5d24dc388f23c3c0178e7d07220e1c6e186630cf219fc33e82b11e26522ca46d4931ca9522e9b5948a9b870aac565c8430c8b19343b4847f0d8911e6155864d0722015c025805505123b5c72a8ea50c8a2b2c23c8dc327571d9c8f9c8430d89475e3ae86d90d8a47cc3644dc39d4a39540cb86630cfe19f433d8eef1e263cac03091d71d82370c29d91e3060248bc9cac91512b210ca9b5c19b032e046c08e81191d1d4c861838d3e9b8706640cb818c9597012c72a802f1e2e11d4565867f0cfa19ec7778f131e5614f48b74acb80aa16dc2e28769094e064c882861b0f5614ca504c64d0edf1d9c36446458b7e17141148237045a3c2c777923b1fca19fc1128f2b1d820c0402f86451e2e15a42a0925f23aa255c9248f1308c6450a322c47910921b2a155c391051a282478f8e7d05563c3c02b804b1dae39546e18645045208ec11b822d1e363c2c777865108f2212433f86ca8c8b0e441468a091e3e39f41558f0f1b86015c025802f0ede3c6c76b81df1212233c72a864523d63c4c2288acaa3d7242c8f546459e363b5c0ef91251342240c85282770c8a39542df83870cc64c842288f13097e1a2c3438f231dde095c79588850ea601849558d2d0f9a1a82990ced7159639523b7c0571dae3c7c73e81df1212233c48190a500aa3a940258e55005e005c00c819726421dbc789867f0cf63bbc795922f23ae0c048f18ec08edf194476b8f1f03be242446789030c8a07249908f130ede1d8c42181928edf0fbc78f85c90b7e16dc2e289d11e4618d4368866f0edd4c868f291eb89823b04747811d2929370e0258e5500ae3b5c0178391070e3c5c6e1844f08b23c4c78d84c10cfa4004747805d023a4e54114822d04463bba6e1c04b1caa3c5c02b8ed704ee00bc2df85c5159608a411d8237045a3c6c7858eef24763f947958569291a3b02565d48f03bd0aae73e8f1f141200bc1c8828d0b9216dc2e283fd0c86126c25a8acb04ee3b5c02480531caa3a941558f170a6211549a08507129e2344065938901262f5411493208557012472a802f23d60aac8b2894f11a2525c0248e55005e08a49c442ab87220e1c1c6845708963c6c78993ab097e0aac8f284c1049a090c8008f231e560cec7478f0b1dde0a6c1838dc2a3d7012472a8053071a07a40f9949908ae112c78d8f130cfa4dac8f582faa93307a40248e55005e45944a788d1292f032c0498b652643018c030805d1e263bbc9908e8ea3d7111422a91eb1e2d2b2e2db85c907fa12d473e8f1f07220a345654da1819a3682a4ac05f0121524e0cb9491826e06fa9cad39503bd523e48488cf271152362a08c308edf1dbc4535487863e478aa2dc5f128b5)))) (q (q (ReplayFast.packedGroup 6 0x20cc59b483f803e008433c883e9cbf193400f8021071a171433c91d682b3453c0ac48b9917239a272dc9311309370e32686c89a8f1f842b24bb38a7e45ba5c9c1990066278c9c08e76970f065c0df4b7f80924d52204c657009611dc2044b378ece1b1a566cbcb01aa2e4a557cb8501aa2dfa553c095119643fc9229164941b17dc9ea4a0985b2316241fc64d071a171436c93030c6a20fc419878093ff27fc227844b1e8527fe79f84551ea5278e01a80311cf525160319171249123962828aae8d5312fc45c845708a21aa245cce5f0892396a400c8cb01211aa625f8f3e8c27015438d440d80624e22155c063086106560cc805302c1063636c917c80770aac73e803b1e3606540c68f0b1032524c72a8031047a11649c488cb119e43fc89289a7081a0fd41fb8f0f1e2619a4496440d90321034787863d24124e8449687c31e4e3bbc33186651e5619543ba81d3257e3c8a206c199033644dc5068ed7005a18fc0e986a50cd63bba179c3f507ee121a0c6c19500763c6c1558199032e0bcc0c6818b06020c7c1918eef1e56103445c8801155a203410587c300c2268472a90ff0d5110362e285710b7e15941fb8f2b101a19ac29d81990336065c472802d03a23b5c31f822f0416184c0308067122e39547479489040d0bce0ca81990336103417983f5128a00b40e98eee85e715c40cc85b70b8a066c787815f1d4a14c42838a5914aa00b20afc1990b6e17140b082f302bd251601d8f1b03fe0aac0ca840d11ca39f41c8819903360fd489b802d05123b5c1178a47145228940658257014a27fa472c44508a6234e78788b18cae1022206cec1032a00ec78d8e7d0556103477788b1117311642298e5500963c3a458c8010cd62ab42b88e7d072216dc2e288b11e5622e435186a50ea220144098f270caa1dd443489450f7e057417885310512105c30d48b9805e26844d390ff119e1aa49c48e54916320348fc4801845e08d476b80491ca910367608f1b081a012c02392c90d523c3c7528f2b1296114c283880d0a8222c2206c40d1e263c6c556802f1d8215c41c885bf070e171472a845911723c3c4008f2b0ad215048a684db20024dac5b44801a47608a411f93891dae232c87f91252412101c0f08f270a020b5432a8829100122e602f8459155a00bc02b80551dae3a9411d813b253e232c46788e5224a269c0f082df1e4e1f0c8948f2a8f87199c40686a4881b00bc76085711e3616fc2e284250cd2113429f929b00da159c4a9895b21fe23443548e5513c6024c243840d019a328a354c04b008e3c3c4b68ea4832b00ec78d86a9032a1f0c789948d045208f422882351e163bbc91d8f2b00c600bc0cb8ae7290e3b04469899a8f87065401d8f1b0f8622e472a47c3832a08a4354803b1e36012476b822f0f8522e611482350f873bbc345822307220e1c800419580763c6c3548aad117200bc78b8e7d05560e443e184452926395422b84511e1e3c4c02b84a705123b5c20d819503c2242446791eb0c461dac38c47c3a92600ec78d86a9155a22e40178f17055639545048acd154e1f0c7854acd95ce0252556c63d0c7e3c3c02b8ed68f87232c89290ff005e2b347958835166e2e1c7878aad00a63a949748f270eea0bc43e14aad805e3b5c5568058970f00bc02b80551dae3a940f082d505be20047934b37a24a43fc0178501080e3c3c02b8ed7032a0782566c8cf134e232c87f802f0cce1a8c3528751100a201c7938acd0a0214842038f0e959b21a41c8920b0c3a07b41444aa7919e269c465912521fe00bc5068f0f0c7a101c2808acd0d4a2a9c4078f2a959b19943348f23097e3c4a553d2eb128a3c9a506c05700aa3b5c8aa8ea49413018c030805f1e263bbc760868b121522e6354802f1e2e00ec78d8e7d05560e440cb86370c32195c32c86551e1e0a2476b8f271412283472a805908ae2a9c2808407129e234445c93771e162b9c04a806100be2b32573c19726012b26031806100be3c4c77792951d812a9e78d8e5508ae3b5c5538909155b4c640f04aa7919e44ac8b280cd012a018c02f8f1312163b02506cf271dae3c3c2db838d0b8a011c752853705fa142c16f8d471b1e02840658bb294133b5c7878f270b6e0e342e2823b1caa011c752853705fa142c16f8c5c8d533c5c0cc819b0d5200b430f819b03323c5c354802d07ee3c4c01d8f1b0556281c78784492926395403186690c7a39f401e8a090a0248642034a099e2e00ec78d82ab140e3c3c0cd81990d5200b41fb8f132926395450484791cfa16fc2e28a0d1e4e2a9c114823d047608d47858ed71dde07ec91d9397044a3cac760856f06b2201c2a18b36954f0fdc78984492926395401e8aa71d4a2e1c9744aa783320582354c2ab140e3c3c01d8f1b1cfa0e440e882890d52115ca4646a99e36074476b81d31dde08bca498257154e1aa454e4a0d9e36281c787863d1cfa00f41fb8f13246a20144208f0b2926395411e90aa941306640cd86312375281e32b84730813129c20f41958a46148475282df1e4d00ee73e819b0332102401d802d07ea3c3c01e83f71e2618b43188479055619341c8876915963c5c223819505123b5c38c864b093245944a3894f214a45844688a091caa49245038f2b1e1620cc3638229048e44647774a098332066c2418ac9019604dc5064a0780c6) (q (ReplayFast.packedGroup 6 0x251485b90d91e5519163b485c90b7e139c09a812f0076397c268443988ea22c21c3c4450896234a075c1291e3e10e40758f1708aa3bd478740eb887211141c3807f1d1e0fdc094912b1dde018404c80931e3e397c7918e690536244446c80eb15ce4b3473e40eb888a0fdc895867d0112066c3b484af0c8a36140758849050e094a21cc38700fe3a3c1fb812922563bbc030809901263c7c21c8f1708da397c791917b1cd239f448a8b37119e39d404a4439870e01fc74783f7025244ac7778061012610e45648e7c88730e1c1fb8129225601fc7778061013219f478f8093166e496404b8f0f1196232487f90a5241239a47938f230eba10e49bd438787ee04a48958eef00c2026433e80931e3e06640cd803b005a2cdc92c81d11e1e3b5c3258387012e232c87f912526f2457424c8d24870f1934222845527563c5a094c0991e3e004401d80511e1e04a422584551e263c5c33e8aca8253004401d804d1d4a013c76b80511e1e00bc04c80931e3e04a47898387155a3c2c9a189091e2e017c8f28ec0870f04a441f8f128253004401d804d1d4a013c76b80511e1e00bc78f80990126018c4848f0b155a3bbc094867913c60a4c1c341299dde3c8c09489ef1d1d2ab633f82471dcd242655691ef12110e1e33b91ca82530e441c382b10076066c0cb81290231278e00b80190c9a1b643ae863513c61c540708716955b192c9ac490582ae2d7241fc09901123c7c33e80110076013c32681990b7e17140cb876908d244ec6e186c504a620cc1af8849031615a204ccf1f107e026422292571ced026604c8f1a83fb0744027802c813320fc0448f1f155a0fdc04c802f006e00d4019912b120a07f204cc83f155a026478f8f0f120b195c9c14099907e024c78f819b0132004402d81bd895e3a84075811b04e60a1c0de4099955a12fc04c8aad07ee20fc044809307220e1c1588eef1e460184482804d009e3a9412b91771e2e119c2608e551a65241678f84af012606640cd8ea1005a03ac08d81d104e606f64828ed681332ab41fb883f2256013c04c84bf023602241c88387032e130415a8e7b221209741ad81bc813320fc55683f7225601347528093155a20fc31e8099119643fc892840707ee44ac027863d1dae055c0f041fd9dbe3aac32c8e9d050e07f4177825a955b2ab441f4e7582363a82556c0931e3e066c78980630cd239d459b80951196233c87f9125134e3a0425780eb00a201345568f0f1d4a1a8c8e3840725d21d44402850124163c9a740c0931e3e09cc14389991dad2cde0cd8b369ceb018c78f819b023639d4017803701ca12c47874e7582363c7c750811b0cd2024c78f804f1dae12bc074827323622662692c27301d52cde0178037006a3c3c76b84b1050e03aa41fc03b166e01f4777883f1e7e3c6c69280311cf934963358ae7012645cc7894b37907e2cdc78949e393c60e342e288690f012cde01d805b00222b9c0498f1b08a219a49c8866908a2024c73a9207166e34947404ef98c7a45924f1c6d910fe1d7c3a7483f8076021441f807f0022024c78f84bf1dea278c7774ef588be22c24f1cf2313c600ec02d8ae71cd2245446780951cef3c6c22b8f0e9cd319c41048e5585363a3a5c9c45f02bd2cde04a92a3172520fe78d8e7d007601fc74780851dde016c0498f1f107e2b268bd84bf1e4520fe222845702be3c3a337d11110cd088687a886682bf129c7e840939e3e08a4110815f1cee19bc74e803b010a024a337cf1b04763b5a049c09302bf057c72a4093844219bc1148f3f1e263c6c564823b0cd23b5c2178e9d12b62b9c73e88d10062024a337cf1b047a3c2a110c229044219bc41593028cdf3c8c0af82291dea3a7472a883f00763be40428f130cde11143b48ff88cdf19bc0af82291dea3a7472a8e7d006200ec02d8ae726c920fe11082290c9a39a2110c22102be08a477a8e9d1caa00ec0408ef9107e00ec04185c90b7e01ec268422184420e1c33f85bf0cf2221459b815f1caa3be43b383e911412cde0af8e550cfe211477c422184523b9c114864d1dea3a7401d801103f600840af8e5503a20e441c3838d0b8a0cd459b8ef900fa088415a86d90c6a1e8c3c04ef99dde08c47854b378452193459b4e9d809e3a7277ac15f1caa057c7718ef51dad3b9e3268ee69deb19fc3268229046e3c2c773c845166d3b8e7778ed7045a395245ac8b525153ace7ab844b1e8d3a7632c828703f1057e0af822909064d7a0afcf1b02be08a474e8eef04663c2a74ec0771d393a86257918e82bf057c75080751d813a861148e9da4e200ea0afc15f0022011401d415f826e10240b482290b7e16dc2e280af014e1114240848308d6016c03980770ace057c2988ea11d3a19640fc82871dc63d1c7598f5722de3d8a771c1cb0cd63a3c73e8f171e264ae47524e9d8b8a16dc29885bf02d2159c74e8ef51dc645bc773822f1ec53b8e7ab822f1dc53bd676f822f1e8d3a76759822f1d393a862e285b70a6216fc0b485671dfa3be477a8ea122df14fc2838cae90232044997514f8722066c07280e9009e0a2a89bc063128e45849ba512b8332066c0e98085005924163258043120a4572692c23d01312abe55780cb1a4944a62fb81ae9ea718e411a86a29e8717841d588669e7f3c6c2288f129cf702149b34e779dde08d478d4e698cf6) (ReplayFast.packedGroup 6 0x531e2f394c6a99f0b1c85a83cb10b64862a66c5f92181532e0f18290a9931ec40f582fea98f123c25a84d3270d5316437946d298709b49ba46df892a1d0436f41a9a12a03d40d485a9035d53061e9874905621a2496c53ad8182068a71acdb31e3e38d298fd3ad263e4b62a5fc86905fd52f638f94bb8f924b62671cd3701ea338a787c38307163c3a9d7cf3f275e06b2a5cd387296f16c42e084b4a96b076417f54b383ae4dc2a54c3b52951441ea1a9107225152c60608e68a6f31d349bc54af81de4c22a56c85b04d20e5aa55c1ef0f620be20d4d095124206a449853378bee4cda186c30d053d52a64ef89eb294f3c6c4a1544f8f92513aa52c0730155528e378826104f552861cb82f703da46229e1c1132785527e0f18254a93b1784433549b857624c214bc37f052e0c52945d28b114552661de81aea53b045494e549783320b2485941118bc20eaca4681a08217044408554958fea0cd2a49cfdd287640baa47c0f5077a4a12a46c9ed2151522e48e88f4a9131e144a65487881651baa42c081044550be3de82faa8570e2c15854138f062072a06d0c907bd4f8e84b83dea7bb0d3c60c53d587160ba414453c3821a00b29d6c22713a601f469251eb8b2a47aa98fd31f13a602040dc53ab840240ba9d0c0c11ce94e4612f8396a7130e2c1c8930ea70b0e2c17c410b821600b2544c3f915114e064db82fa96870b2c3c048b5916a41ca568c2f905f6014c0fc4acf959e2b4431a4b4196822d0c31a537987a6445a9bac4950dbd4dc6164802c861742cc86982cb0c690a8e15188ee83530a7418581a89cbf0ea42f08e5f246d4db64789236a6d71e0c17e47ed8fe61fb29b4c26b00594d9e108811105654d96158935905694d8e13582b8a61f434c9878396a6b301f4112534f83c6095a9a0c2cb072d4cde07a81aea667103c3dd8660a65f373407a8d16a423484417e5327872e434c1348634a64b02044e9531b941e462298cc05108454c360118190a60f01cc69252e980ee087a85fc265012642fc14452e386fe0a7a05dc0bb04e14b860f6829085cb0a2c1728396a5b3180c1ea8884a59f17643788866a5931d2431a47ed8fda18d2962c71f0eb14afe27a852ea573033c08f52a384d24dc291ac59724694a2e3f18560a50b17d40d7526591e234d292ec8c307bd49661e68396a48b078c74782f6a48705cc2fa81aca47f1bbca17523b83d6097291bc5e128ad48d62058534a46326042f089ed28ad486631a8737043a0cca908c38b051d1cde3ef87e70c691cce39987370c69481e163931aa3f7078c12e51f983de47be132828aa3d710d42b551e98e6a1ce431a513f90a244fa1bcc44906f12ab622c8aac9213120c484406b8cee01aa41fc839107d3f3e22a8fce9ea719ac7a9476f80c21dba325c64b269d475e2299264a39711249085119877e5032752c5ed1d492a9e3328aa693c744644f147698c761da28e2c06326e946ee019949485c30d3417051b184664e828bdc459264945de026930ca2eb01ec942517380c24e128b8c043266d214e2c292368daf214c36b44f187e613c2162c1cf0589231e1f888c6891b0fc424648af87e222ba8b7c3a71ead3cfe2fb8f3e9e470eec7914e75875639d28aec04326f145362ec9412a28719f4921512b88aa48c2839c04125d13ffe2ac8ffe88c30154230499b80da266a838d073100e203c40690709e2f180478b511987ee44aa888c0572665436623e92e0a18302148a650b780ae4712843c3c1212a42442fb8f3f035a1f240b485689ec717443054f578bbe52127a3cfd124ae0a2279fc3c110f53cae1d585e111e242640d093e321513c9e10791bc9e4717cc9e14f1f8bb6515a78dc5f7212a42440d6830910f534d62ef8d349e2f0f4408b81b89e2717bc3044f0f85923a02785d44911453a162f685d50c113a0e7428e830b953bf60c392e2861b424443c830d12613bd61a183e082b302d401c81589ddf17c4428860b227e261438f9095234a03bc0d74edf891e433c38990ef0522196c02b91230f7207ea760c6091d57448443d4ea58ae64302750c3cb27593a3e1c581e305153a0615882b5016e4f7273ed3cd05f139de0f193cd27cd39d62f081a29cd3068c72fc8f913d6219a72ac07d234d361646281ae9a6b03340d14d2587aa4b1259bc48f094a172a565c23f24750de601b863d0cd2025c85588cb119243fc8b084070aee0aaa18dc12723f50c6618d837906311cbe368872e959301849934aad8c7a48c44099306954f18e4967456da59617e423886510ada4b842f184f3251927be021864b080d278e328846326d202142109143128b178c2479344921319fc12492d909c61b22469c0751fbd01ae94d921b00d507f60cc819b03f922c62aa87fc907f21a444d47698cce201c352475da2ea0822322c8130d49082e182820a8b7f129c38a438781be1c520dec3352211024e049948c8253010c325915c81d712bc38a40998042421a049cf1f025203ac789838700c60264326809303361da421c8f0f0c8a11fc0de8f17006e3c4c03185bf0b8a00ec5738095128a232485b8d351e5642948b0867b22321b1c77782150102159c3ff46459e3e026409484391e1e00dc0758f13070e018c049864509322b9c55346459e3e04a40758f13070e026421c8f0f0ed2193404986451e2e2b9c01b8063012a))) (q (ReplayFast.packedGroup 6 0x1f5c8d3867f26ca37147028e011c061ca48279069101e419a9b2ccc51896332c66387cd0e5241a2981c25504a61ac405452d1878e06fa2dbc85505ca0a2c2db82f110dd424e1db9428855b0fa41564e45a5f24b4405345299f0e08bc7c742ad8616215408d8529170e42d460c830b0a520f144458897112a099442a811b2942075c1658e452602424c1568685044a0084040953f037206342d793030515424e1e28855292e09948d293650c4e424a981c2cb03de0bac0c6886e9c8b099415781171c89424e08581ed05120a2c070831b297d391613290db29c64c0c9ef90931c8a5014721551f83da544a981c9e1260607bc14554e3a9c6424c68b83471a05538e72283471c0952861328ae7072d14a6185888b0a51438600c802b02c114a62948c18a07314e4023801d02c13f6ea918c748a530c2c9808197078e225444b951f058e52b4625852929421f5c6638ccb198a1ca487047d78d0a1d3a294d51f18960b1c08d83332a2206c40c394e31fb614a43eb902f0536413a3ebc5290fae332c66287292071547e6258c752a3e5502aa5c74728d9528633f94a0aa9319fc36355478036087aaa2c0cd033d550e1d58d34aa2b1c7ca1a55098f962832a7ac3ab21610c2e1859514a6eb19fc12e430b86160f1c980535989f21f743d18b42a3a31bf49ba86349f0320dc44d47e3878217dc8e894348617545498087e329ea3e041b0835502360c2c34294fc8617065c132939726b208949b281b9004254fc18585bd0db20b929efcd151a06345c34d93dea9831d342b0868926c93e067c0930086170c2c8be4f8199923e043f1954329ea54240cb826510ae530485a939926b2020469255438fc653d40cb81d304ca550c15a954514d2533aaa2c685044a020478b5543822e1f8aa7ad4f5260154fe008801b03de0a2c144871101c9424e1e09092aa77133c2b55511858e0cc2a7ac7e304ca54423f1d4f50fc6321a983c075260d4dae1d5936a8fc70fa43f1552ba2a60e5a734c3ab0bc239a2a90c2011f1d0a161428396aa3b277c8488f22aa37011405347e3a9ea1f8c6435519a7864c223f1ccc91f021f8aa83c715232d1f8e08d87e3037d537e2d785b309a15286a9d86c69fef1db43634fd39cae3c3411e8f1c8fc71f8c7e9867f044601f4a8e4fd38fc6547c163952102361f8c7e9951f058e065c73d8081036206cc0be82230c4a189c30c86851fee4b04a508397231207b40ae932f8f7a0be27fbc2c7032e046c4028ff7265e07b417b82f900aa20e424394df183152c624784d0a65f46241cb92c18b8e13427fbc2c7032e0b547cf8e572a0e3e6ca508397231207b402a8f871f3208e43254fd380ee54fa3f1ccc90fc63e060f183ab1f024f9c17b8783029e42a44f690b09f0317841d5838b1d1e431437094b099c701d40c547e39896046c6718cc90fc606fa3ebcf81258208c411987d71f013e867e98f0c9f0308c47c0829b1f413f4e77882311cad1f8e1638331032e05f40c38183295a1f8c16394ad0666331c5348a6519763cac4f895271996215c3f68397294207bc8c482f9009a195414847e3858e0ccc3e487e310460be4a8c81d12a35338e6648ce3189631d47e98ff71132223c6658bfd2a5233127eec67b11093f6e7ed8f8104623f7281ed153235a0a327e9cc4b1fa631d47fb8899111e30641008cc519963e3c8178fdb0e5208f408e87591cea23044e04fd3836231d47e98ff7aa8230627e9cc1904023e3c8178ff7047a0c2481b882b2079338e08d95432a7e01d40398c4b265e338c7e98c74a65f2264447952b1fa603d45fe4fd39fba3f4c1828fda99c7338c07a932f1a0608041a3902eaa87046ca9f807525a155061009523205d54fe29c9271014e07b417b838b051154f62fe87fcaa7707bc32782f8aa370b1ca8d55398d1201f4111553780e654c40535535829e0bdaa99c67b0ff550561d590b111f25052a98c013023154be27f85caaa5b17d41e08f2302e64742a95ce011a063814a94c3bd29ed549e1df93f2aa332d1c59983bf0be65462a92c2e9072d548e1a38cc6a9c701d4a7180a6aa430cd4344822300fa4c22a71c1ed29c5547e10f943b2a3b0204984551ba9561cdaa8cc87b1e5627c23f1c2c70fc60ccaa8bc07503215456a7a8c86aa2701141445511822e0abaa87c07b22a5424e13282af21b603bc38f9093225154360f78e7caa0f0b1c7cb8f0d2a0e0cc419a80772625541e1638197030605f4a83550b80ee0892a84c2651a0a226aa83c53929410c2e42c830aaa0b3f1c7ce811d1fc5540e22286a4aa03097412a94ff80ee469a98ec077263953f608b91a4a9f749e417f54f9808e0bfaa7bc729266e424e8499434a807060ca0154f587ae3f9a92ed25d13d553ce2f99118a9e3478c97c54ef84ca3412a76c3d1216547e638291f89a0b0f4468254eb8fd2061c19a54e987160bda968c07326111f5e3b08f9e8fa71f4c3eb88a725a14ade04092b6a9cf004410f54e5a882442410f80810ad5533e16394ab216a2164a67536ba16242a40a7936aa9c7011c17b54e198ea0d0c60c54df811e325a8c1d1830f3d4c7e30183d5263d5376164814105ed536e26c80aea9b30e2c17e54d7873e2192a6ac7f511094f769ee8cc69a0b1cfc6824d1199e63c7c68854d3843a46f2a0fc5b7283e024aa68c879101e1d62a14c7cd2851) (q (ReplayFast.packedGroup 6 0x170429b53699a06012417b4583998e32c42c18c96a6c74d8c31986290ff14d8e9b187f90c624da49a053638c4e1a049b1802ca9c3180c08b8f170e9a1584a4ad4b109a64a42a10d4e1190d506e08b923290f321e47f353018e3e03bc15952338e7e0aca43cc3e910f148662c884f30816444a8e1c18328353f6e32a87169c8707cc17f42a990fe0aa271fc26b286138160ea81d3056136ce24a93449af717ec4424d759fb630626b5c23b1f2d340e17b909d03f133ee94e82af28625082679c213056521e67f388791991277616387b10f4648624e1c85b246521e698081971ad60b1c0ce83c510f2270c4ee889b10ae21fc1cb82a985520cca4eec9c30e3e21e49808d6b058e2774447925919f6032c9188f2b1b66390c71f89f106f617cc43e49c393ba4c040cb8d6b058e06741e282ad1a0633ca48fc91f138533ce17d82f900a6046c0658e05072639fc8e182b490f3067439f89dd1ad621e4114819d078a4c0416382ad19e61e0c17d82f915a20744029861f1ae933ce67989dc9ad735ac6644d798e8a1d2c31a4d6b9ad627749188cc49ad733240ce873f13ba4c046b58d03033a35e40778d7a9af308a44488899032e52526b5c9dd033a0f1444c82ad023633ec6bc80cb1cbe3f1437b8fdb09aa35aa6bed0912a2a21441dc9095212244a4a5080ef1262097c15a4d7b8bc20f8a6bcd493291935d608b8f170e0635ce0c1817d005934461c58ab5822e3c5c1128081055d21e60ce83c511322244163811b170e06fc6bd82fb05f2014c0e893df29d61c7c39c8ab510f2083c79383330362061c0768ea10ff20e4c31894e2956b0b1c6be8ab51af235cc795815b13e2042c4c68d111ae953ae16394eb156a35cc0ad810b05661c0c10d802c9af71e0c6bd820f1e4e53ac199818725e153ae79381b128a1538e1e290d305f60e5c0ad9368a97f178c6da54b5822e3c5c3819474a9430eec2fb8f3f061e06b2a4ac3c528f20ad4159870307160e4c9c282fb00a630649b3821303d629a4016930f028205140dc953d0f0135ce6b9878f1af14d0642c9340a927013402782fe9af74f7c6bd4225844a0ad2a46d1c301c6006c1358703044b0abc3428224a26b178c89a4da7819603346d35445928a167aa14c8f128ad067608d819d280b0fa40e346cf8eea1b3c3de540387aa061ca4a53dd89e614dc299859124ad4ebe27d85ca91ef23dc9cec39b07bd4e462fc94b0a6371b0c054515785f642748ab87bca4b30f34a754b1d963a2c7c01650dda13a4e7417b50a38bee0f0484a9091275d427617b865d05f538d63e4856e9c5b13642cf4e018106064243cc3cd28051c1e16392588b470be432c8ad0840b095412e8077221906a62f381a8833b06747f341a98e0e21ba0cec20503523804625888b13ba0e9c0658261033a36cc15d82c710f224c442885a31c86515c47a891d284a1b84379886f0bce38b2702d3911b65380644b82049b9f522c13f4dc58cb24372186c3bf12420c3213cc3b507bd081608d81c71992312c13c81a913ba032c1308dc5058e36ca101c205040650626c3c07b031509e66e78cc8833b0e9c4778919033a361c13c4db3874e0be417d81d9029e36ca6e7cc4b0352213c1d589dd0196098491b88ef11ea247413c81d905f20aec1638931112221e26e6c15b2785371613080cb074e213c91b88ef11ea247413c89cf03b2380417c83b7293536d62c9909c9b674f740ce4d87829e52d268bc5fd037106a60d48fe6854742bc85441a98352222c68141a99a0606a43dc87ad055a312c68b8c33112e0a8a68cc729077e428c88c42a384c232c46658cc51e3e0efc39482a29a2f0ab40778c33112e32c46658cc7198a3c7c4779091212653cc63a8efd1975345634c875a9a2317f40c381b89a07277467dc78319e74f7c66449dd855a30ca43cc3b7077e38120d4ccf313ba09843dc87ad055a4c6c44b81a9058e0f0c67d8d191a22345447787292122248414f887903fe511267dc0f519f638e42ed83e299f74cdc47e88f12a5238d20d4d31b0352345c68c8d111a2a340c4779091212506a613083a7035223bc78f8e352a5238e20d4d09503524cdc70249dd99e61ee43d68dcb11163c7c4779091212a373467d8dcf0bee0f040d681691e7e1f243e68dc5058e2772679c2ad19e6361c44b8db32a52222c6da53f58d121fea9efd48d246d4f76a458278a7b308041a39492a6cb08e481b531b877a0efc68c53038b8616d429852d18c06283a7eec6791fb941a61df872927b1419e3a0954a9c071dc445a45298a52404c9fa8f9e8a5314a411a823b200506ce0d9818302fa4c6a4d1c9af13452d1e0ec953495bf01cc03b82ae952b180450742eb87160bac145430ba7ba321a156cfe70616046c156836103c62a541e2826527d6431414582cb0e1e1c4c43482ff0636493c15a82af004e063254ac30b055a0d840f1889710aa046c96888951116380c16393e705ee4fac3dc87a70f6e21ac434839103aa09a414892272a220cd410b863516821fe456f8b47141e0efc2fe94f71529380e18582ad06c2046c968888b112a078c44b8855170e434c833870f0dfe1c4c43493e7270a0bfc16590c5009a493c00d80271c05419e185885502360ab49688361170e434c445889503c6225c7478e7d05220bdca5687b90f4e1edc026816100560074701c6352606) (ReplayFast.packedGroup 6 0x32baaf4c04929494bf642b82c725f9579e6088585183957960288055242140de65f857319693e3eaf2902f206e08f47c755e5abca3e7c1198f96abcb08d4118904cabc70ebca1255e19122071aaefcfd105e214d2704c5d30ba238226d8cdb109d636aa9b8d0d326e20e5aaeec96b0c15576e85783e0a0c70a6c83155d98c4a18643de532f83a2075c99754d7980216045fc525d873e4974a6b55d7a6824742997c6330c424cbaaeac5811829574e2f883b31b09574682f8f9d08a2416aae7c3bd28b557365498a8b28462a5aae5c67123b1389e2e985d10b9e389aae4cc370af630c2ae3c5c109a1214e4298cbf0af2326aa17c2fb0eea50ba9fbc1b127860b249fb542fa13a50ba986c96b0c1915162f685448f5f006c98647a18f421ebaa12d16f21924e7248cc91928493d5e06a86f31ead56ee0cb95bb037157160408566ab2b08743a582b2923355cc48c51b593c219e48da549d875623c484c8e75293a0304aca42e38f2a0b8a86bd11921ae48faaaac1bb17f942c61d195552161570e86b8866a35309c48d455c18cba1efaa98c0732a6202a2adfc35f041e484c75055bd81024432addd5b3072d361eadb8d86a9930d94a6455b98c9a0952ad9c3292b6551ee1d7947aab6f008c00e8118ab6b0b4c1cb55b3828e4f863be82d291ff0ee447f41a58746176c0d252e384020d1c97193e0ab631794297499393263c8a850d0a10541468e1d191a2ab5f02048855337877e4cdaad6c5fd240956ae1e5955890c71bc4431556587a25592ad4c5f9210d569e0c38f16ab4b0e7c84455a3ab3e1f12ad0c39f10cd567e3ee84f90ac91dee343877a90c71e44431559d8c321964102559b8ade166243cc5f910f10b5e84c886312360e0416b827aab230794ac85097a12e552aaa9d553216151ee19f947aab33079c12a47278cb21c52171c3a305c65542348c7270d221d62acbc6ff0e1e1fb2acac6e105214eee1db93baab2717fc31a87ed0e8e2212aa0c3ab2a81564607082888eff1dfc27d82d2ab1f0cfcaa553638e264d8c86742a5878a0a92ac6c20f0796436a27ec4fd0f0151f615e947cab03560443e547987a2045ca3c531ba636094aa3ec33f28f9562e42c82d1072d562601180e4a20f42548489106ab0f1c7c43b556ba16242a40a7956aab0b23c4aa85583aaa227b48a65581875656024d1c9a30df156064f889f9128753ac4a1557f83a2074c12a557d898e4c22171c15705c553460f280e1052143be47788f5212222fca684517832e215430085e7091e172c50790cf0e2613dc28b90ef01c2036c6b99518aaf718643a75579876a55de1a583dca7fb24e484893f2a3471f341dd8341057a17dc79f8a0d234627cc077825f12564ff415754d5928a519a3c9c3cf29a91e1e3c387930c2d55d633e8634aae7424488c4f57a84a522c7ab5571a12631d2ab7c20f1d420acc154c38b055155b6361825a924f0f2c107835b2ada24044fb8f3f286a1f2438f8926aadb0d6c1e085f7225206b407781692ad355a4750556b8f0636d2a15c1ab02d2511c793887f285555a61c58f26a9d70eaca755567841e484ca2381b11d415596494893104be3c5c08b8169055e07fc189519f87761f648cf8f22aac705440aa88b6aac30c94157555f859a0e5aaaec65303f5556e3d0918ca8231d34a085559a12a4244851838b220d0a9613289bd13e223f488342a1854a0dec15055578ca60a42aaac8f913d6432aa3dd47b1305554e16f90a8aaa30e8c2ed81570341553e78b910f2835553649d954b875e0f724dec3ab0bc223c484c89bca9830f14a6051078782441aa60c26529815506aa189ed247d490e1dc9242aa7f1e449ef553d93be25faa60d4c10e9a436a4dece75137a219a9e7c5e1279e5002a9ac265156b0f4455a5523828e0b4a99ac057266953ae478909921620b7485448ff82e617d418b88ff0359534e3bc81471e2d439e32787be85c7439c17154c5802a007405347af8f5e18d29b1c28d0516013c9a952c987f60fd429750e1809e013417b4d0d87a234323a1c743259133ee848941690f3134421a84e684ff0e6c13f486b8db613420cecfe707d221e4445819c855b00440b0419d833a21e41568cfb10d543762d1886e9a2303b46814cfb858e046c0df91c3078a2e1c4e1885521a6225468890dd19f63c9c10781b1030e05f49b18332a1bb0064a368d7585f6014c17c4d11858e0874a88833303621a041594cfb858e340c67d85a3298933ee16388550f721e9c3db90e101da534c987486b9a2221e408d8b8729d606741e282ad037e21ac86e838b05960b246ba886d19f5369e023825299f7215486981170c020abc15a8a0f031a1c340f5864d01d20bfc12e804719f535d608d886f0bce03a46d38cc5186635d47e450dd90d621e40ce83c510aa0ab417d82f900a607aca62886d2a6a3c5c30090dd091e03b427a85caa98b53dca46c0ed1e2d21ae43c819d078a21a4435948d071621548698601141e5312a46c87910d61edc3d38855033a437686981170c02283ca91930e9aeb1bcc6524d11823606fc1568879112a35d40ce83c51a22046c61980cb1f8a523402690dcaa6b270c17c81eb0e31531643787b70f4e35e4158821329893c6e1dd8f1b11dd548e6bc8cf2aa2b17dc1e081aca9ef1ee42f2886ea2530f0489454eb912e21e2a71c5e3096a))))) (q (q (q (ReplayFast.packedGroup 6 0x586405d860109aa2a24137857109b22e440cb95f3159a225c1e383e926121754074859d1dfa13cc2ab84d10b66171c24b876d21a651d4306815d130e23c429387830a42580c5688b8328ae34b4694946b1a452b465cc85d528ae30ec568808f16133e7c7cc84491f352b466d1946b1b2d2b365c895f30f53514444e4527ac1214da137d6190eca57cc05d860117221364a28889d078e4c241f48197151213542ea80e90eda09bc26885c10b66171c24a84972bf2434ca6e825d159a1eec3d4863516122b4429882f7083e0e2c00882b5032253947c795e70a4d2b46869815d05da00b41cb8081056609c2566c5c10b6657e412e81970b8e434c24b80e90baa1804544930927f24e140ae82b50e0e51d49b888531f1e149ea828b8284df02ec5c884d92be61804a28889d078e0fa426a876d0ed62a2498484b7252209bc3c187bb0f522b44279843d17162b3429389d125d92e2e682839327112b368a095df15992b462ea90c110a6577c7c79139171509be25b8601032e09bc7e882ff05f20e3c28c426fa612020c94880e90c022a240cb826f0c3248ec2219511159b3e3caf38acc84df14d40ad815d01064a4456884f3087a14bc5a185b521a600b431a826f28612b4686095df15a151463b594f6a7f317042d9853295a3039c56882c71c012e46b0c8b909f8f57744fb4eab9d56182a6d8d3f913092f5e9fd8223079a060c9844b91a80a18040cb80bb2be6135426c87650eda2a247e395f104b609740f481c7112e0f1c71393090bd203b49b894511a0a52d41c590372c2e1834244898711e236c45c88f2b22de2f5a6d8c8f11c4e515c61d8f2b1b6251ca9b8d309010218045448197228213442e38495092e09c49b85141a2123bf48604fc789aa501426c91410eda1d9405d859f1f8e553c1599511206e2b32a88c6011dfa49dc935d26b09a13f1e2cf914120c22b360748fc720be3e7482b950508ae2b329fbc5ef076a0e6c8a55061abce40dc7c78efd29c93ff62f78cd68baf5414ae885d69b9b17bc1da914a9b43451c1f04b09ab2a09c43834145828a058256bc1d12c652abe1da913e836b01f46d040bb817606fa073c0150592056c68140bbac3206c40da81170c02065ca0280e701de1db47fe857109aa13643b584c10c1a53dc4c388f10b3a13cc2b78aaf04b609748fd93f71caa3f4431682c701760e5c56b8b0922de284256bcf2b15ad2c26306898b11c251740908f1d1e423c54788845109362c22557c4d91ffa57cc073876b0b3a13542ea84c10ae21db40d881b50226043408b8601280a03bc6d08f8f2a222e0cb1a8aaf279a58ec6e6815d03da418429082fe955f1754557563b83a20754144506182ba07b402c4ffd81ce1db40d881b50226045c300940509aa13643b584c127ca214c7fe825d23f63f4407490609ffb36847fe53f7abe24fdc12e53cd81ca07b49e690e0a7ef07a46e6cdcd27ed58ae1e08d3cac0b58145b1428189ee0a02afdc2cb2bf510de21b868c97332d945b98b710bde265c5ac4b9197322e74a358b908e0f065c3835623913a455e38494f6898b3f4cb1540e7ac32135407342eb87f618c431387fb0ac9039e0df80e7038e225c1f4932f09b2065c300810d0bd2167c3b5876d098212ec175829103da1314429962285d70c6c072949305d6455ab1cc5ef0c1558de087826521a20a2c02780e4ac6b0fec31886270ff615ba841c39d03452f3e5e790810896420ab19c1d5051558c65e78faf2c5f11247d94bcf88a2115c83b45d78bae2f3ab16d04b1f3a08dc808562b9e2a395c78e96271e2109e61cf8278ac5315fc5b3562780c6472ab12c57916d1039eb0c80e6a4071b840494da1a8764c4c9b74aaf8c1a262c4708aaf28ba04841f1808f1b412f562e885cf17a9449e1e0945a97a7455cb0b838f224d039ea0284d92be613543b5876d17a6480c12e81e92be213042cf889d01ce214c262c4c507ce06fc0d888ab29065462073c25d03d2039cb11d1410b3e418682b8fc720c2574424d8c9097a713043b6940509b22f4c901c897038d2f4e2cf81bf022e044c0d8920317a63ff2901c2230c4a480a8a0cfd10836450432d82fea40701f4111943b0c320b1c3de8ad09ffb412c7fe8f8f206a5744901905a97a73e3caf34bcb8d5644325dec64f0ca60be22ebcbbd179a2f2c5e985d728d546768ce831cac43320c2b98c84ac3f32dc2b98cc0abcb43d44324ec180ae57926e3c5ef1d8218241df83bb130e3cac6e3561d822e06fab0dd46d10dd586644c81c6971758645c1cb8b171a51ac5c156199a5a17bc30489872132518c8548d2a9a5b360c9ef8d2cac2f54bc8ab56158bde3b02b09c307101e355aa97c2c9071e0b2ca97561187820ee463e560f844e1592b06c3bd2bd5582e1d383ab187157c60e895f0ac133f4417f55dfabbe095ab03c5b32bf158162c28b6eac0705740f48058abbf577c12d52ed883e005c31a428185924bb20d5c5f1050206aab00d10f056557fe148828b232e0e2c87055f99fa257e2aefc2ef2bbd57f63dd82f8abf71ea48c655f98a620bd429755f78026004408c52f3a5e62dba289c51d0a252abea2e80cd155d57d64b7850cabe71374af040298052062aaf8c1d304a557be478916eabdb195c20d53198cae4c62055c079009202aa67fccff035957ae2f88281035940de81b857b0b02) (ReplayFast.packedGroup 6 0xe3c1c4833110ae20b43fe853b1de23c3475391d91d8523b678a84491e2111966fc8aa3013611141258241049e08a42de85c308ca59642b78dfd11da265478a844508923b1c77b8f2f24da0c142a1880f122647642cc89651d5a1f6c29287711e9d26567b084491ea123b62de85c30ade4e1c23d85010a4623b479e8f091daa3aec4ca8f7c91db0e3c17d965907120cc44e58ef31d8a3cc47548f3b0276201c47649cbacb2272c75f8efb1d463c1c184854305ba374a4e5c80f060e37fc7698e9b1d9218ec16e8771139648ba6ffc80f24da244c4b28dff0a863d7c4ca8eae9bff0c1c42a91d91bfe374c3ed878b1d7137f62de85c30ade59641c78389066211148d895f91eaa4e1c7988efb1d923d84b2e83050a8247646fe8eaf0a5a212a230c65f08c1597640688191e7937e60248df9013557e62268f18a36346c4224844d1e8946c67aa84531e8137e622296329beb13341464b7f88123dda551c24f1e3911be2e995f888cb026c03c844516fd026e1278f1d2cbe092c120822901350bd6798806f1de5081e09589d6831f203c4068f32813742941c4838f1de23c34335926d1d862a8c4d090ff23620ccc7968307013648bc10380671e2a3a4417a846f0aae063a17acf0d1e5a203c02488571e320bd4788865f08ca133c20f8df91e4a1ca426a8df485eb000402491dd001a482475385011e520bd48d751b1a14a3c349368ec322c241d478a846b25212a8e9368ec30cd6215cb2e92eb1e5a3ca48d88f190672209c2ac8f1515461ff2b2fc24b0482093c1148855128e267c78e8ef11e1a19ac9758f290cba597479691b11e3211ec4138f11220218f428084070a4a010475351b18cd646c440c8f110aa61024790565d8cd6203c35285530c7a3c842048f10acb7216c42c81d107ea197c31a56598cd219ac77d565788123d6ab2acf591e92112c73556538c7a18ec7a756518dde19bab27c63d0892471ab26c6790d0a095ab25c5050c8e1e7ab24c53d0ce61f6ab23c66b0d49480633c9200916b0b7445a475d8cd61d72ab0c38b2ac15916394913eac870ecc2f8914aac830ea4378866eac7f17c42e98d84ac7b23c484c896b02cf059c854563b868a552a898c48f2261190e01b8643080d47c601b823d0cd247c49155635a66214fc30a858b0f3e27144bd563380ea4d52b17c6150f3d2a8e180922e953f2a84551833f153d461618090a5245d41b629f858aa0a319dc8c24fa7a0da41ac22a8fa6a04741442829046a03b408c80e850520415036a06908a9f8f15cc7424fab8bde3f1ca0b4fa59f4a14147d551218be2182c8908f3e8b6717042d9852eac53329c06a8c34ac4b32cc662857f1931588e1dd96178bde3aaab04c5e30a5d581e86096038fd249da156c01d055948460f19210abff178430290f5215146cea40871510b646caafcc5ef073e0ed43058985130e264484890991186505c43283dd0f921e0c19e884a9e1f0b2c6bc8f0eabbf0e7c3788937273957763d6886eabaf1d5c45f898aaba32e1c4a255c7a61a2502ac5d1210c1955de38687b510dd553e1e093f2aa8b0e64abb55118bda15ec304541da29a1e6ca0e550d87460682560c07d1581530e1df9614a96b0d6cab351178bbe551271fc3d1222d20fe3b5883e86f3018c1bc44fd821e38fa168c2d109f952a63a294c2a9330e449e880929ddf0f047774e819c0a3a02a2cc5f728b123b603788ec8cdf174c3375439810650e2a28cc7f0afe320a1ecc39d07b150c60cc958a8177137405d53a98c9e54326d8c5ef1b621822760c5571d814c163d992c928ee4c149d485349b930ed41d883af1b91304660a857f18214fe6600857b17f54a3e2c2928ea6e326fc17b4fe39fc6418e8319034a6330ea443252ed874e068a970c5ef0be233aa906d4a9284547462bc857f16550f661ec81a2a0633e648188231208d344e2f785f10bda344a8b3c5f122cd27b64f69422a2af02048dc508f91e23cac73a838b211d418628a851305f527561d989d4a0bb03d4a4c5059aa863702365d5f10d9502ee05d81bea0ab17e42b34fafa49e0bda7cdc5b92b8d3b0604184429b8f006c00880e299ff33fc3054da38d1618d26cbc9870c1535de1e0913e9ab333542c28c9e9a5b12c498c4b63ac4a2d8a691d62916c52e46887856481771d9405d4b0996122e44228845720a92f4e5c8823d08ae411a5c8d0590896417205dd61901752e2e90691c49513417c7ce823d2095175e760841c84df18d413491d0817702ec13795f309b2175c3008b8b09aa2a245c884d1092e1dac56b8bd3113a0f1c98495ff0b3a07b4a3a4bd3a2ae167a5c8cb91078e4c242ab859c972322748ab91fe97170fa4b11859e8baf136405d860109aa09bcaf985d722ae22741f4876b2bfe2e2c26885c12c0d2e2e05d860109aa136413795f30bae455c44e83e9078e1dacaff876d23f62b5c2ea9309234a2a248a092911f1e44e4af3860d130e3084041819703de07b45c5843d02fe4624aeb4b8b8f5e52cc7958dc71ab21f646bb45d789b202ec30084d504de065caf981c7112e0f1c8d283e9261217a45c584d10b8e125c3b5876d279a47ec8308291051a07b40d985d6971702ec30084d5038e225c1e383e904de17a498481970ed612dc5e9922725c203b25c1cbcf0a4d2b462f783b5159b0e748a545279f5e58bc7dd426f8eca)) (q (ReplayFast.packedGroup 6 0x7443458da30cb219749538f1d2746499ab31c05f1765499e7868f291d86205402f92670d4d4a9e78e92a72747496c79052a7806e49367868f29102a242c3538f19249a268292dc753097e3c92925c4bf1ef147c67888b0f0496074432f8da31e2922d67b98f491eea3ad43b888b49b47216c42c83f71b452c3e04d8b0f1cad458e29e9162800b1b9c002894ca157092c11f838f08e647c49c34b0f884a092c11f824301360e3c8558b0f088a113cb2a93871eca47c6290852305f64a9a587c24b048642ac11f8f3500c647c4b2d86891eea492c4ad88d124b600c474393a31eca20442808b0ea49747c4b2d8663249547c612582432156018c7a4803724b623248f891612cc6018c2178673105a3dd2b31c0632156092c1218f49006e496c4649161119643fc8f88f65225649247b988231ee9496e1148096a3e3018c464916123e2496c7ba51f180c6461c29d842ca157092c114866908a242ac32f965b0d1247c4b3292eb0aa620644078f6d2cc63df22a9c5530d4e16fe3a8885b10aa16fc790520f80c6483a8f8c24b047e3c32855c24b047e3c341148f110c7a00dc228806323e2486c855567390b2215c344832f1005461e42c8857230d59c6915921b900a46ae3a889caa30f1a243fc424b84963bc28b4c0532719245642c8857106a0932296c44920e5103642c88552435092e04d824b1cad093634385550ff1092e126840d04961144030916884971034852899f122a233c48790ff049a092c11491ab0a5a461c7888f1922563ca2b37cf4f10263d128c3c85910aa59ba322c63d08ae48e2296c6450a5a2102322c52d0cd619148c3845f1e2919165c9815f1ebe3d542228644a30f197c1c985b50b864e1c2668533051a461a8d5c24b2ce246ac953567184961da420690a5133e243c87f824d0cd659c42338f14ace3594c1148f1108ae48e43528501100a167a206c24d0496103422c84571e3259c48d5c36506c246aab38d2a71e2157e67a095c1897e3d32953d0b7140f015c1c98a06908318e431d8f7717263d7a3b4c85910aa0bc442095c0881b08a4125824d081a0316335806125560c0456481cb10ae3c4401b863d254e3ca406286a50ed220144098f2d1e3222c4afc8f14818b18f401b83ed1342269c87f88cf1df248e4839809509321404753805305de059409c88a901e20314748831b1cfd4a9e31e885910aa0bc432e87c52b821404402840721c6591a206c24d049608a442d85c710b20e542de85b510aa07441fa865f081a4a9c3bd8f2d0ed23ca4b37c2f110765702953c40d0cd6018478a95f91e524a9c29655f990aa215c31d86a3238e4e0e3a895f88a5b197c42c885505e21f1429685211d4e45ec78c440d934e233c4cf9383081a39fa9c1c65f27064bbe9778f14acdb23244679161134e4144353853b100a1ff290dc2f12b81461e17790b696230fa48d54a07a746281c1464b0f89524e4a126c24b049a3c7257ac65f15ea4e0c7434af5872603045c9828c8497026c125825a92a301844a88eb4906311149489654849720c40e886532aea599c786824b0136216c42c965b0c6a3c542de838910ae0e3c2e191870896486c1998f2d16221b0c58a8af50fb22c3c421856496230e3c1c4833310ae272c3608b1516221f3457a521b9056461c225885510ae292c360889aa30f08a442c88571dee19dc8c38f5110561fe43fd853b0ab20c04232922f24360aaa8c3cef70452461c48a895924923d14b35c8432cd31db44e556678136395aabac85b10b20fdcaba566588a2018c94956638cbe216442a852110721ef2b30c67d04b5576642a8805100e063c79d85212bb1597e22880612525596642a88572bf3201444d5267934e233c5d951fd8cd618ec4d586a31e661d4c5038f36a3b314843de4f0389823a5a764cef71df62e4c7814dff80c23f826fcc4bf1cdd2ece22b91fc841701841fb885b10b2215c0e8965b0c6a18dc32e8bb31bfe082c40185551bf1082e76a8f7d102a082a6fcc66b00c221642de88570b8615a43fd880504161a947638ed31d9637e44d04dff9766216442b8f751e923dcc4018037012e15544658f651bf343fc8954bb390b2215c5d98f751e92200c22a85551ec92ece42c885708b2115c7a88f4515f315544014af788a2115c7a04aa38c721d4c35048ed9eca1144733424b8136096c12588318d5e1aac4e5424b83a20e3c1c483310136096c329824b10b62164b2d863511da210c12d85bd0b860fdc2b7838f07120cc457b883115f22a8c7398f6108963d42551c85715460c1c1888ec495f3394c77d844b1ded2bde36089ca95472bf457b87cb15f1272e42a8857113523b61fb838f07120cc4114846510621b0c4e58e591de63b147998f3111da3cba4e5c5bd0b860fdc2b789cb1d7e3bec77f8f090a7a0c2457b49cb87ee11942de85c30ade272c76a8ecb24ce3b224e5c3f710ae0c1457e8af715f21f2c7398f611ea23db4476c037176520c62de85c307ee15bc1c783890662215c57a8b0f162a1f6479e8f09060a3b52232c4651cce3d542258f4488cb119472e844f1e81119622384551cc1092e42d88590b7a215c33d88030ff618d44189482813708a4120824b01362a8c6fc846511da272c343965b1bfb3c642298f10939723b4afc8f14932b3ccc2268f3091db111419c88ed270e0ce447685232cb2) (q (ReplayFast.packedGroup 6 0x1094b2c85bf03e613122dfc2d505de59640558ea71e22380c79441f3890202b2005c2b10cb2002c79087531e39002e158865d2cb2196431b86730156026c0058f6f1e963ddc34f89a1133e43fc8b0852d1336494475b8ecf1d2e050403d812f22ea4cac29d82ab1cd9002e1588f192cb21f2421280ab013616f442a88570b86002c2b789cb108e16542c98e211c3e358c7068e1910e617643028987213245346ef81f323da3f4a005c6d10cba187c31b8f190ce61f2415883ef0156026c426885510ae07440058f730ee216fc43988751136211c79a88b500a61cbc4a9894d039a073c5a58b3f10be218472d86048e5f1f241c4838f133649447668e9500f605048dc81910216088c19945bf90ae3342005c6d10ce60fbc42b869f133e45844d8899b24a2002c45387711da63a6403d85bf0fa238843978d8109020a4c7388223046a3c1a2dfce1305561204738400b8ce61a7c4cf9161001626a2158c2b108fe194c2df88250df211062e185b50a5e16f421287c90aca3c4478c84411e5123962828e2e904b16f421285c30f921594329809b10b621642da81d10d5a18d404c8027003255749828f111e3214f459585070a0a3a9c9738f288b7f0ac423f85bf0ca602ac04d885b10b216d40e888ed0d5a18d404c8027003255749828f1105aa20140448f2d104a20cc48b910f1e323ca47d088e4922f3c647948ec30c8e1414b1a48ed8ca6026c796867b1fed1be604d885910aa4b9c98187bc856316fc37c809b0ca6480404480ab07260e2442b876d0d9a3fe415888ed108a3e82476cd691ac61ca469946f98136194c9008f248b7f395c09b809b1cae120caf485bd084a026c3299201258114861c9852088831414404853d1c5d02ae22084450b7e3f4405588ec8b7f16fc22080ab088a1be49c3966b08c91be622080ab0df223b6232966b0b7d21063b6889a8df31be42df809b00a6194c0fc84450726057c254828c8df316fc04d84450df220fe3b686cc8df316fc22080ab013616d42e186f9266a4abc23246f98b6a0e3c2e187b30a66212417d45bf8b7e110405596551cd63d64227824b11d91a5657b8e61089239722dfc0ab088216fc730844d0892399c1258e5c8b7f02ac22b845108b23d041258f548a4304cc1464441888a093604d935e8497026c5039110827316f496040ab888a02ac125813883eb026c1c981f503f61964146424b8136479a055c0ab1062092c7a4883101362bd4888424b8156111422c824b049a110411a8f1103a2197c6d18ef0849b026c402824d2222596c290880f100e57642068a071ed514862de83f703a216d442d85c7072a197c3bd809b2222281c7b6424d900a216442b8f4508c209347a84461900a203c4038f2f081a3d3a220c3f7084a026c42d85c7072a16f42da8855071e074478891110cbe4cd4b2d8fd1270e09cc6d1877b05aa198c34184990a0211042df8f691ef6118429082fb1ef21dc43cf89c513421a843a886f88b7f596c331865f0d2a1a8455185be8df3211c99146959fa2126404d911104e626844cf89ad214a45cc34a86978da21d4c37c469597263c0a220cec91e0a1b443a989a31545092e05583f7084a111442d85c7072a16f42da885703a218dc34b86390d2a368c3bd8ec904960ae67a29653107e3d2a125c09b07120e3c99a938710820bc43d9852106663ccc7b683071aad04e60558e5d088a026c888865f07262e4c6fa40ab87ee216c42c81d1027218d422081390572115c2228e5703a20fdc04d8393071e170c02480ab03f247b4943814d005a502c08041398572114c22b84450cba196431e83ed07120e3c260813900b6020c04280791c9e394c7338e6d1ce2392c33584bf1cde1b4414d89171ce62454198824a922f072c3b883110c2e245c10641398c32130432e86590c7a0fb41fe85c70b6a170c22184bf02720124029804f03e6399c7368e711c9639bc72685371c9212d476085550cca1b44285849b016a393c7398de7162e01943b895630c2d04e630c8443097e130432e86590c7a074455f8e671cda39c47378ec10aaa1d4c3328e4f1ce61dc409c861909823b041c485bd161f06e40df41399c96019436883f709ba135c09a8e4b07da0e4c2e38e49017e00f424d80b5005a2c8409c9418957f026c05642b9813620c415c8e6b088a479a418c1d10ca655d215cc45507fa111404d8f6510622afc5878ecd122a3dd493b8f0106220e4c1c484bf09823dc415c8e95053630fa587c91501360e4c1c4838f06762be68008e7a957f24547ba87691ee61dc432383ed07fa026c041890b0aae4e2c914866309823c047b88e950396018414d8abf060208344878911129a23643688f6f1d3a3a1c08e92cc957f16d42e18fdf0a6e1662418c089088a026c1c98389071e3cd455f88310106242c2ab8f7524521a2ca1c84c11ee23c0415c8e9504620c1c14d8d30957f3cd404d8389071e3b340de8f01066208c49ae424b90b2215c3438af8837b49dc55f90c081370e4c1c4838f0136092c121823f23e21114587868b2182596c85592a71cd611540de8f64a54f1114860868b07260e241c7845708a606f473350ab888a4304345839307120e3c72e8f4908b23d140ded0011d8215540de4b0fa3e22c3c1258243013639847ac845908ae3d548558f40a3e32c3c78a91f12cce092c11f82430452) (ReplayFast.packedGroup 6 0x1394099889f06c607d215cc07725f20c7c096822525d105ee42a8e411c5e1e6c28285091bd20bbc7564165800a15c42e185b50a5e000c158884b02c901062de84250ae2170c2b28f3d00823cba0b2c4411e59010629e88e4800719a400280ab0136443c001929b1d85000e04d86892a160c042e184250b7a00142b8910f0ace1f2440980ab10aa215c4a9895721fe4754879816500da3c442829209000601020b2c09b221e3b0a020c53f1c66161c718817b0ba64482002cf190572120402081f302ca001415880ab05ea20144168f5108c2589c73942f58c76215442b889b0ea23f4c33486a3133e458478885971cad0ae60f986690082059400283ef0156026c42a885705720bd4230882d1c3638942968e2288c33cf411e82331ce61184784452d8cd2174c2f78605130a261c848909910f621dc1b883bf10ce1d4c36889c9154d0bd602081f302ca205478642b98c762a946b38d691ac2174c2f78605130a261c8489099282e21ec43b8d5b06e2219c3a986d11ac61a8c44c89a129123592020c1f310ae010431e86390571010600282f51342267c4d390ff119e14b40208f288b2f19a48e24041a2c20014055809b03a2197497380410b2e3d4475685bf09023974031929e8b7f458442d8859155618d434490751ded165e32e80ab10b2215441c87bd0a02101c00089a885eb001417a852d9eda3dac32e88230df10bd633480ab1e520104351921b0d49010604d92e70cba19a40b280050156216442a852d1e7a3cbc754882700821ef42808407128e458417a8fff230e3b1429d806d08610bd633484250156026c1c48857071e0bd47798431046a14ec72c87fd0e5e0cc2296c23d04663bc432e80ab10b6216442a81d108c239cc41386890f7a461c31a85911495118604d85be82cb0594206c8471621101642c88570d120c843fd44019e923ad4839894722c2100434490751e01100642c88570ff21fec29d832120a23c02126c521015d059600284250156026c42c85bd10ae170c7a28f6d02ca3dac417824d1d62131430c87f923261fea126c42510b2170c42b85bd21723bfc4a4907282cb20a420640b19ace35743cd8d428017012417794c502c90016158842500161d441268401000a3d940588486800b1004126800b0ea219cc15883ef0156026c3b4848108c210147358e710c7a201c34f89a1133e43fc8b0852d1336393472784c522d2140400244058016093420084610ed219cc15880ab0136165c26282ef0c6e3c7420289a121fe48e428081628b2f002c126840108c21da433982b1015616d42e185370b2e3dcc75a9073128e4584155853b0f39165e03187690ce602ac31e92930809118624087690ea219cc15880ab1e92118472e96530d3e267c8b082ab0a76165c280879c8b2f02ac3b482b11e92594c339875108c21a7c4cf916113363b1c2408e5d055614ec85289a1138a3d3c3b885b50b861e7c16a85970a6e1e76423859a8b2f026c26291690c32165c9cb836b1dee0c0411a922e8803093400587510ce60ac4055809b0b6a170c78c876908023d2423096530d3e267c8b0899b1d8e1cbc72e82ab0f3a14dc2628619272e3bdc11a88471ac910063b486730156026c426872f10be18f4200850122d221d47388405133e458443944058ea202ac202869e90e719cc43948758a0218f43a88673100e142c34f899f22c23934439c2ab0f3b14ec2cc440190be1d44426809b0e5e1da433983ef015616d42e18005098a14dc64940058c7a02ac04d86190cb24e5c0028e711eee3c1c91c90e31ea5001631e8771100e1a7c4d090ff138a191420384010f3a0014736485f8562213404d872f0ed219cc1f780ab0b6a170c7b98e6b0c8e1dc442f894710e6324c29b84c50c3219649cb8f6f1e02072c45386d10eca3dc2439c5010a1645a475a485f8c8e02ac83992391d6a14048b4484d8b7a1f242e184250ade4aca202c8071e51093678c81f31e22002c158824d0c7a1d4433980ab1e1a203c42f869f133e45844cd84051fa509363a886730156026c915899f22c2266c1268ec50e5e471472c424d8ce61d44055922b133e45844cd863d10be10141268e56880b026c397884c849b19cc3a88b8b2455002e788800b03f7215442b83e9113d002e0f981fb00160ac4055809b2cb2093442b88551fa6358cb278d691ace35844d085d30bde43fc89f83712ca21012426c5bf1d7d2096199823122bd07ee1588f1d1e32272c4238805090207ec0058673056202ac04d965310e620947a68e5d1e5e465411e86a5133e45844264825813621d48ca882490eb39bc79c8063047a472a439cf1903f6594c4e58847100a120400582b1015621844398f3910be3c12439c4c7104b20947e991ca90c33bdc797885f80de3f82058c0491e8a18f433980ab0b6a170c058852f1ed6201c34f89a1133e43fc8b0852d13363ac49c68eca904b026c031806d10492136055809b133626a4031882580d23a4c7258e8b0e5f012424091ec898b014c9be400b9e3207cc3e4871f05621094005868d0c32272c0fd8805108e594c262872f013616fc7e98c1a8e5f1d4c79044c5856202ac04d885b10aa1c5426285bf809212049a444c589323f4c8e389a121fe101672b84051e2107ce1588f1c80173c6400581f303f720e44e541f38136074442c885b0c6a00640fd80990562)))) (q (q (ReplayFast.packedGroup 6 0x5946fc403d83e6031401e80ab0136049403584bf1ef204cc3a881fa826700dc1f6863910aa215c0998f05039619ac11a80611ea62ab44d0899f1ed243fc8528467122a190c77c92ab1ace35a47bd878f0dce1f4a099d27706020c847bd8667100e1dc434f8aad133e3da44e684670fb614ec8604125818a00f431c8125097e119c34780ab01360e241c78f39047a04cc48581bd06623b447828d530612082a099c68b0d0e3c146ff8f7a824b0fdc062803d0156216c42c81d1024a198c31a865d026505ee40988191e7504ce34780891fa600dc92d924d24cd049634780891fa600f431c80ab024a43fc4d0925b0d4504961fb885b10b207447928f190d0644ac31a865d1e51031601e86390d1e02ac04d86d10ea619940bd81f3018a3c4472b8f0d1fa60fb401b81250d4643fc4d388cf2cc63b0c0fa8f19155a25b43b781331e5107d642b84670aae35a455292911abe25343e88f2c8267026c0e8865d25ce04ca092c6650ea61b4431c80ab013626844d986a31ea608f40928ef2818b07cc0bd803d0ea607d44cf90a5018904969348e7a80d7026c42c88550cba4b9c03540c58156395c0928ef1046a03120fac03d0156395c0928f531de107ce0018f1482f7000c78a8165809201e42358abe8267368c751403d80063c544188f1d097e026c1c98389007a2be404d8ef1046a395c23591e6807b3c4401e863d01563c9433296710d4900f6055809b134243fc7908e9d1cfe00f477c849900131dac0044125813602c61c9838915f101ae3b4817a80170494a8d400990b621543934005877e174cb0a40038156026c0028571000607cc334800925ce0ae4402800b125a47744cf916125363a6c0358ebb221e41d4751406b8cd2458a005c0090cba216442a80050ae2026c97393030f8a0bc40f9866900061094055885b0b7a170c0e88ead1e5e002c2b38ec700da14fc94d806b1562255c77b863523aa1a2492f83091ea1002e004865d10b22154002857101364b9c98187c505e20e3c0e880ab0562000c756800b26d20124b1992f910b6215427284e10e2a1482005c571084a121c72e8063253e23248b085bf24923d42004c1f30cd2000c002857105621094055809b10b216d442a88570b8607442979653001259bc7a786a5133e26948b0892f25363b1c00585091d5a07d42438e5d0162492415582d505de3d4429d8f2f0b7e0d4c30c91de801715c42e185b50a5e02ac04d8d5d090e01240b24009800a15c42e185b50a5e07cc334800305621094055809b06f2002417a8d5d090e012400584611356204c4d0899f23ba43fc8b09209253600f474d8e7902664be2230c66910aa215c75c91dd27064a82200c75111350bd628285071ce2002c75c400983e6000c00283790cd202ac00485051e7639c440c81f5125a3b4c4cf9161253500260f980050ae2170c2da852f00060ac421280ab0136357424381f50cd215c421285bd0b86159c6b8853f1d8a206400691ca800700142b882b1084a026c001848700123d2473582f525ce4c0c7e78eb485eb0bd415880091e92000c7358037000a15c421284870156026c2da85c30a5e3dcc282912b1c1e251c4a5894f22c243cc468924920da3dd4766910f1e021dbc4178f3485eb0ac40048f49000a15c42128003090e02ac2da88550b86201415c852f1ee6510c40b85051012376479a8f7505de1002004c003000a15c421288590b7a215c2e18009100a204c40682b91ce23df411a90b91e0d0ae632e86f880133c4415880050ae2000c04d885910aa3f4c004865d25ce05ee17893030f8900261588005000615c421284871fa6026c2da85c30a5e002432c84c51cae3f3c7534009800a15c42e185b50a5e0ac40018425090e19a47e983ef01563ca479088550a0a383c5858e111cae18f4556912b0dc6251c41788a70ee23cb2001c09b00064b9c7888ea70156026c15880050092000c973865d0ae21be49a982d502f625b44a391611296239c93f8009135105ee4028f491d6a141c09b92f91d9a14fc998861121d9010629e90e91021000e0028571056216d42e1852f00063d247b9804103ea3b32020c5050ae210942de85c302d214fc2b38cae8007000c794400b81361314177800b0cb214849d84003800a15c42e185b50a5e10942de88130006010415c81690a7e159c17a882f02f50bd600280ab0cd2204c17a8ef70a0a4cc2220cef105eb08cc78642b99d8607d6024809b02cb04dc97c40418006594c00285710b8616d429780ab02ca010428285091ea23b1c756916910c101060018165000a15c42e185b50a5e0ac40208f2d0a7a204c2de84250ae2170c2b282b903e901062de84250ae2170c2b288130b6a14bc42580411c5e08cc29e8f0883eb0124055809b1c5e07d470542b980ea3b0a0b2c5bd084a00142b885c30aca204cb2986690b6a14bc15880ab0a7e4a6c4ab895912ca269c34f875102ca141471781fb109505967a88ef70ee20c44b244003800a204c33485710b8616d429782b10156026c03b800302ca4a6c4ab8965057214142848f511d5a1dc4b2483010612542c797861909890ae629f85bd084a15c42e18565009202ac04d8e2f1c1607d442541658b7a109400285710b8616d429780030aca01dc40980490156026c1c9838902ca0ae476a8ec70a7a1414705817b03eb029c024885510ae) (q (ReplayFast.packedGroup 6 0x112c1fa905686a70fdc82d824387ea0fdc0038465088a18b4313861f089e115424f86c50d9220142858fa710564dec83f907d0486154c2ba850306a61c54230907a84871dc41148455089e0fdc1fa85790afe19d48228243204a00d4324937705b6460a285c3f507ee001c23284450c3e189c24f88450d89127e1fa83f7000e1db4232cbcf089e116422a9078800f001c3b6846507ee0fd424f8447089a3ec2281c7ab07d511961fb83f50a4d001e222862707ee0fd400384652c624dec7dd446587ee001c31384450b0e111c229937b1f69118631686270c3e18c45a08b1f0dde2d12003c5870c5a189c30f83f70c62001c29d8f9d088e15e42ba8b4106a60fac58f8715168a1bbc7db43eb87ea0fecad840078b0e0fd41fb84650b7e11847df850b0c222cac1ff8b1b000e17fc50785e703e62ce2003c5870a060ffc59985cf166a27ec30f8627088a0fd41fb96311f761b143238fb31cca0fac59e85ef105645147e08985131619cc3b885ad117e001c36a86d30ea9001e4a6896312a622bc00384328c2316fc1fa83f72c623eec30f8627088a1b141fb83fb0bf21842285c61f0c4e11142df83f507ee58c47dd86c50c5a0fec1a9852f0b5e179438a8fbd0c22142a2dfc5870c5a187c1fb83f507f6111c2df857506a614bc2f287150a163eda2dfc61f0c4e11141fb8587088e114c7da86c51f720fd41fd85bf0a5e16bc308c82b0ac916fe2c3850514b1161e1fa8f988aeb47445998575165d154e1fb83fb2659142e58d8b350dde2ce224fcfad08a63ed2230c3f707ea27fc73142eb8be20ee467f41f383e629a2125c9ed22dd07ce0f9824b05d50bd62f5860a85d7006401382f501ca127c22284e705d61184529849f075617842858d35130e183430585850bde154a230c49f0bc20fdc47888f9130e27ac3068f4308a61614223846109361db47e642eb893e178417589870c1a182c2c285a70bde11842a98395872a550a2a9ca19111a287a230c60b0bd6118459145218042006405442f589ba0bd426e8137026a07cc2a9824b94b2178c290824b0ae2261c3064553893e178442e862d0c3e1c542a989870a16294a2a9c4450c4e187c1fb860d0c16114c22a84470bd63ed47bf8fb70d8a126c23042ab839a073c1c041f383e60aac2a984dd05eb29c426b82f514a5154e24f82ab0afe18344c3909907564f2cac181c721323d0c37088f1146e29dc5018363246e423c51542eb940623c4aa18a52855707ccac1849f0c5a189c30f863105d62ba409a813709ae0aac26e8b408a5b178424e8f4285570064015802700422c7442e862d0c4e187c31883f50ea21bbc38a82ab1f96532c06a8ace8557187c313844507ee0fd43648b0883e7560c24f83ff055607cc4c3860d05d6135c58f452187ea0fec889824d06a5062e3fa818a893f127c52984d31495142e47890991cea126c7a1449f9496136426d849e898b0ae459e449f94e25504501446187ee0fec306860b0ae217b42f78b1b1a8e2ca21cac0cd093d0d4e2f192c885eb0eac2f09651247e1bbc2d3849c85e3235407e42ef876a0f72175ca15033a2ba215cd48307ee0bac0c38a9a856329dc2bd8a60855723c484c94f50a1642a2126c783029e0442125c3f507f623c484c94f52152053c3c1853683e714142838110837b1dd4197815f90461ffa092c6d90dba0ad2062c6190c461c62055d24f01d2008c13981610a0245c2048c11d0121026e1d486f10ba6219a020c4a70caa1dac43487150c361b747a3403d8db255ec38a40098086101a001c09b0006197c888839302be2154001865f024a216401e88050f7a06f404d933505e24b9cb2d80ab08ee11d422f840b008200240624041800611d401e81bd10323c7201ec00303e6117c155803d049606f404d8003266a0494973965b0cbe015c0558041224507d63f2856480830b5428087b3183a08f41198e4d1cc2394c02086891ce500f604d800322220934125809b00064cd409282f105aa596c32f83f50156216c2e383950b7a16d40e881f5007a20c46d1877b1cd63c044868f74807b39847ac8475007907d604d800322220e4c15881f527250ac612581bd0136000c99a812525ce596c16a80ab0a0207cc23a8eb51cd601047ba86891e0208c44a842ab8136000c888824d88ee1024126424b81360494001933505e23c32062c8571d523cdc79a8e591e62597434086891e723bcc3a9917b046a03120dec09b00064444125809b024a4b9c0de8eb100064cd41788f332cb6198c0558fd108ee11d422f8e671eca3d54019823d00c64882125c39303eb12a483741258136000c0de81250cbe13142da85c30a66015c89141258006049402b865f224504960de80032cb6026c99a82d500ae02ac28081f308ee11d422f81f51cb23cd47998f3b1e62204c31d8063024a3cf434086891e723bcc11a965f23f9082e40a820a83eb000c0f984751e3a000c0f9847708ea3f4cb2d845f037a198c32f80ab1cae07d42a992eb041705ec7b541f59e2a000cb2d86630156483a0f9c09b0006197c888839302bf057c6fa41bd8496000a0c7c18f2cba3db20b2c3ab218e3d0a099cf151e5a14f478c41258ee248948c5879e818b23248c2966c8007000c0f9406b908a1b1a01ecf3107120e3c33d867f1ec2209477d400390623c7400180c52bf2031401e80031e2a) (ReplayFast.packedGroup 6 0x1f6c306898711e22a1ca61961515ba0dc41f542f5800e1f2417a855307f6062c313477b87861dea313ca71150e288ca948a3287f71f2400392d9150e1f341fd461f86aa44e22f5c5ef22310fee00387c925b22a1c3e583fa8aa70084003961d23490fd61df964485eb0f2492342b9878a436a158c58128d5062e44b8630804329a4010800707ee0fe45158a030baa515c1f188f101de261c17a84d0804313745158a690baa18c444a818b130e23c4313861f07ee0fd401084e10d8a292c09b8b08831729a4305860d0bd617bc2f8857105620ae40dd818b0aa51dee1aa936e8edf1f2c890476387d2404c7cf823720991d561f4825c8e4f50a44c3450ba37e142c11593648dab25fc2bd88ba8443088430646a98ba6449a343c5ef28c518b645d8866800f001c534450ba05e08bc8264007800e57cc1fb83f50ec618b426c84dd0a162c52316c71f000e175489f83bf0e7e28ca1fdc3f707f628fc53085fd030e15ba2bac5ef10ed14861dd913e8a1714845844503ab8650d2261c3b3273900868b78a528033204430240078aea00840dd80190c0622d400384db0986228a010c57509b629c42ba8021003229a445a8857000e15c438f83f707f6167c2ce85fb141e140c2e685e30ef617c43a68607131622fc28587ff0d321d5446883bd2bd605a42c3c87f0add15d60e38019098b222c31844c3916a215c0cb85030b3d0086010852685e7575c306419f912a0702013c14f0182067a00cc0190986001c1798027088a148427384c514d215c438f83f707f20fec30689852122242c2f7945910fa0eb41dd877b032e55f48988599030e07cc57d44c5888a001c313861f07ee0fd42f38a0f23e61aa475988b8804f0bcc53480190986001c2b884c509ce142c30685e7130a283c0cb8026898b0064003871f0989140e1fc83f507f6145428986d4898b134c2b88a690c1a26148488a870bde21f41b88a530ae229a4306898711e20fae69a8a0285e70064003871f07ee0fd4b3582f3088a148401542f394d22154285885509a60bca015c6952ca9009e1fb83f9162a516454840198c5a189c26384c30e9e001c38f84d709b629a42b8862d0c3e00842938135003206ec30680270e2a43442ba402790aa283c2f288950b3d006653485d50ae229a43068991118600645a78b0716522354583857114d218344c3909906e20ecc1d7923f15362bf447f8efd10aa16642f28a0e803315c4534860d130a0fdc1fc83f507f617bc89f83bb28b20dc41da8a8f16062c0457996511dfa167458285990f56215428a86d4800f1c7c0038a690032009c0e384db162a2bfc2ea8aae804f009c00c80070a16136c0e340198032001c0f9802b09a62c4a015ca690baa006444585e710aa29a4003871f0986134c5078b15032e1dba00cca69000e1c7c2ea80190056130c17984c50c1626144c3909111e20fac0d0814f0d0e2c3458c84db0b0d0fae1b883a310fa2bc459887b907d5131653485ef0be217b459885030989161e0d08d35029e1a1c50942f383e617544858b13164a17bc89f84db0c160dc450d9265130d090e1d38f568057009c31840198a02006401585e910ae00844418a0f0a4e161a015c019004f1c9c534401994d2175438f862d0c4e008400c80270e9e130c26387d310aa00ac414885f09b62a6c50f80e50be2182c4c2898711e2090ca3288e508c2099401d90c5273100ae3e986270c5a1d3c1e2871f2afa06ec2738a87037629a42ea86270c3e00ac01080190bde182c4c2909110ee1f242a98191296a029c17988950d8d1f4e313862d0e9e0f14261850114d2175438f861f0056008400c87150bd2242c2f7860b130a261c84888f1213221dc3e4855310be065cabe81bb141e03b40c884e7071e239ca5a80a705e61b1c1ae8d03104e45343e9485f94d2175441484db10bd242e0f98b5291ff2c145578b5291db17bc2f88a9a8aeb26144c3909121325734a1a857516a5239e0018393051523961fb83f915b65164545485f8baa17bc89f860b06e20f044c38a0524ca2a4a414ca69000e2c543b7cd771521062e53488b507ee00ac01083fb0562062c2b3472791ca1c9c4148a228e4f239c45a876f0bca1c9c42f48e7916a29dc50181bf0ede179c2f28a530fb618344c388f11a6a0e74472c88b148923561ce83de91a32b743778ae2916b221c31848a7873e48fa43ac105038d21ce1cf914890c30cfc1cc90972485217e26d8a4a909b223c0e04831911e0712414c5d5073a590a413d55115dd20960f98ae28e4f111439346f987a61be2409d14707b92046af789868edf065c3b7480989ba071a3ffc1f316a11f6e2c08a588fa72b948b78ac48f3b261484a92428ef707cc54b476f90ae4b423b4c5db0f2a430a397d55112e6143a393c59f000d1be639e82b48d470ed435146e78f5a0bea36ac5e50a6d1b4e47893ac8d470e649fe95788d3f0af41a087cf11fd1a1e1fa83fb0bca14c2341d0c903411a06163835505f519d6163835507860cc2333c36503c60bfa32fd16f0c9343e43064643877e36c2318c1f314fd18461da96148b7f261c84c914c8b0f008400c918f007515d6594942315b5149e09a803a8a1707cc589449f83e6286a230c3c522d9001e003813708c111961e7956e88c3006422280210152001a1a9d30d13d1090e57881572a19001e121800706a6))) (q (ReplayFast.packedGroup 6 0x72401480411e32113478a84590162021425f82591cdd02c60e98da30cae021422c80b104b239b2058c4591cae09dc099878302f602c213bcf33132a103422980791e5e096609b92828267074c0998f33132a3cec2298da30cb63cba099c2590266074c78c844d08a60a3c13b830506a2368cb2b91b086a3196c32a8f4a860b2dfc7a7428f88a611340e9828f1b46570432d924a851f001c42d885923623d7c7ae865b22f909de78c8819089a000c332827723623d7c77289bf04723abc5518ffb22a909de78c881904b204cc058c00307261a2c33280770d1e0e2426080b1200208a41029141154626844d289ad125e04dc9a882770c721b8427384990d2e49bc104427780060e3c17b8301045207141eb889906a214c416f425983a6116422884571ed63d543e98f448267074c7338e71089a114c73087d31cb90106014868f0392000c1c9838f08821f0c12c87db060a1034099875d1ca2399c73884531cba196c4df8041099a0bdc7268e6d1c920a3c13b475d80060e4c2e385bd0b6a0e3c2e1845908ae3ba47b58f450cb626fc02084cd05ee3ac47b3828f1d0609de16c82771a41103679984591cb10c1672984591dfd04ce001838f0f060be4347825908820e240998e511cce0b6c226840d1cc24a441988e4f060a34fa099c003071e1e0c17c844108b211447748f55006a1d749bb813312064a44852926d1d95082e4df82f7238105ee105817b1e651f6e0e4802908821a3c001921f0f87072400180290d1e09549af453190b216d442a85c30f7e187432d85308ebb3ccc16d8f6a8d973d7c16d8f3082670e3c1c483331e663bfc0998f6c881b39cc0018e511cb20e241c78e53066604ce115932080533c74014966b10aa21640e4875d080a16d42e186cb026619442978f191e521acc72b8f110a0a11546ec413390b2216c206882b0eba0e241c7813303a618a419986c91132074c7868fa1153d04ce003885910b6103441588550eba10142de85c32aea18d42b2867f0d6604cc7d08d48881b001caf8840c8d9721540e488570d9620fc35a889a8d97001c001885b10b21b2a3aec0070006216c42c838f05f22ef441b86cb8d9618d433f875d04a61b323aec6ab107d1b2e31486ca8d67000c7868ed905b63ca2202c83721cd0b7e00182df1dba3bac16e8e9e85bf45ac16d82df1d5108260018ed91cfe09dc79040299e3a00a4124935e805310140e4966b00520e3c1c48333105659a2014c85510ae2104104807510b621642de885510ae170c0148015002e478c0c885652aea1acc35c889f037602ba014c00700ea02b405486af0d7e1ae444f8635037600a2350c67f0492542a202c39300061014144885b0b8e16d442a88570d4201cc09580af0152012c3b684e7113612d435c87168d430e242de81b9292118c63b38716881b1abc94044058b7a0e240228131015201d40398b0e8477000c77682d91d7508264158630839307243ed8f1c83f7018c22792f483931f6c0e48ef103f6395c122935e83f707ec42f88290476103479683930b7a0e242e18f1908b21f0c4cf916124923c54860856920020c7c88441fb905e10120e4c85f039220a4001885703fe19ac11781fb1cae095c5888805107620bc4238f291e5a3c643b88459155235a435289a1133e253485286a115921cac79241fb83f6201458841fb90be08bc3358829041221cc352899f03f61a8625f92ee83f720a442f822f0cd6082443986a51342449479286a11e421dac0fd46a1845e1d4c0ef875d1cfe3a44039926e8413217c117866b1052211c4e587510eca1dac3508f251e4226844cf9125214a077c73f926f00b601cc104829b1d2121ce117866b1e3211342298f151e2201e425f84091e4a3c8455189a1224a077c9378e7e90bf000c76c4829800618fc76c475d8536019c3ae482790b2215432d91d8904b000c1c9828924ae239a3ffc0031de23b641168e568fb71db40fd47d38cb6368a318c85910ae54ca313c04722b51736003828d051602dc88d4553879235ea13ec1db04f913166078c1d0696302a24fd621190d0fee0038659031907f600381fd00750f8600a91e0869f0d3c1f043db87320f6a1fcc39d2c750fde3e5941685eb0b1c85142ef876a17bc2e988728043175478991470315001e0108007038d07ce08283d12229001e00380210381001e3008006836f0f449de4007800e0fdc1fc810709a1062e1ce82ee80430bd453481f3098a23b430589852122062c0db8021000e0fec54d911927b62a321fdc2f514d207cc26288ed0c162614848818b07f628cc88c8a8687f70bd453484c500423bbc54342f58baa29a20c5c18b14e107ce0dd81b7836e07cc50f888b093d07ce53481b703e628442e882f50316285c01080070bde182c4c29091223253f450541f3836e0bd40cb81f3143621542f38a9485eb06dc502818b142e008453485d503e6286c4458a1f07823bbcb228a0a836f06fc17a81b7116a222c3ff41b7950e0bd42a980210b9a001c0db94fd07f506de0108a690bde065c0038855112a179c50785d5036e182c8d289852ae62b822e6c18b169207cc44a8b4c8aa729a42f7818b0042001c5388a531ec62614848911929fa28ca1fdca690baa242c1fa882487d70af48ce42f5837e29a426282f5000e0fdc1fc81970c02134408b863110aa283c2e685e70bca) (q (ReplayFast.packedGroup 6 0x3f4c12e802b025220e417c80b10d66353c6a88d4105de352a058c003071e20e417c882d0b7a170c44c813301620b7a099c85510ae34bc6a68d4f1aa2352c095c3bf0ba65912094c825001215c40e4800310aa215c1c789cb104e1dac17c817b05be353c6a88d211a9608242f784a9132e3512020c1c90052002401a868f00060e4c1c4838f0082272c0948fd304ba04ac01587650ed6209c41282b505f204bc09982df02f7148c2cf41339a42082425480e88257001c0e48029001201043478003025209747e981d30ae2216c42c885510ae0e3c6b28d671ad235842e985ef28d618246a98987043a426431a897f1a8657f42cf412983920024020803513960e4c42c85bd0712215c2e18765056a04ac9af859d0426083c3fd81bf036215ba02dc5d9283901060208009039200d402d935f0e3e0024001838f039220e417c857100521a3c42a88571fa604a46a18d4f1aa2352c01585ef0ba618243b28825227e261c6a68d212132263a094c8390d6502c629191330b3205042b7405b80521a3c0e485c30b6a16f40048035105a20e41c98389056a01f40218fd301de0104001838f05f2074c2b8885510ae043c08b80b105be016c34a8d671ad2358466f83c12c7d02c66a78d5119b61aa46a5405b800e148c02a8599213e15ba020c009107220b40e48029006a1a3c00183930b7a0e242da85c30422097402082b5008704ac93c80a9009606fc29b81b12b350106003885910b6074c109863500521a3c0e4800304ba083c108838f001220e417c85710b6a215442b85c30e3e010437086570ebe04dc93c84e705be14dc38880431be6364c6f686871771010e0218d8f1b2a362c6c885d90a41010e1d480430ba60882021ce5f17690106014868f0392000c12e8009107209643304035871e43042aa83890d163b0419a81332211002601a8009008200a434781c904523f4c03b9288807f4c4c19a821e806b00240e4804103a600fc6d1865b016200a40bd8003071e0be434780351096378416f80550b8643042de871b0ad100d601481c9001201040e9803f1b46196c0bd8003071e0be432b90c11e3202c42de885510ae170c94880351bc637846f287e922123c5c8f78cfd1b1a421c1d489df2846375c20a84d51bb24b3c6ef4035a522430429d81d31b46196c32b808505be015442f805b134226944d3912521e6233c01a8ed305b63b1201ac58b006a010c16d8f771ce2077c05481311d11010e42a80431e7500d601a925480b7074c6d186370d4a199492582db1e19010e3cd8c9c807f001c78c8009016201040e980290d1e0724001885b0b8e21642de85b50b8604a401f92bd0cd2010c0f082d504761a2431a899d0c6e0b7c8e38055133e458494d84311d7a016c0348227065e0504746810b038508ee2e185c7000616f42da92bd0086216442a85651c2a212c32d87c50a024bec2c541e180823c6401f85c30b8e000c2de85b5257a010c0e4802902520024058868f071e07843e485651c2a376c9b8884a83c3001c0208f19007e170c2e380030b7a16d495e80430052072409480b103a6216c42c8eed0d1218d431b842a8087000c29d853d0a7e3bb4b398ebc807f001c0e48029008204a400480b103a6000c42d88590b7a215c1c785c30c7e010c32d89bf0c6a0bdc33186890d4a15944d091250476350c6f28ddb03c2085c01f8dd10fb23aea11dc007005218fc0e48041025202c442c885b03a60024021865b0c6a26fc3448f19047609dc29e842a84ef3cc416c8eae847708ec79e4043800e00a431f81c9008204a478c80090162074c0ff868f0006216c42c85bd10ae0e3c2e182f90086195c31a86630d121a942b2884b133e38546b28e251bc245842f982170d964a6c6fb853d07760faa021c003071e072417c80290c7e01040948f1901621a3c0218f371eb63ddc33491c705b626844cf8de1224a458442581e12536000476784310a7659ca021c003071e072417c80290c7e01040948f19001202c402186cb05be19a48e38055133e458494d82770e363b1213bc2db0e363b4a021c003071e072417c8029008204a4058868f1bc2212c3e4804311ce3632021c8570162379442a8de30de2377c44c8ddd1baa17bc1da88f7282d002678c80b1008200a40e4804310be3c440048f0c825321642de88570b86201485c818e8013206411c90f104ee00241bc8f14801318fc42c85bd10aa170c7308e710c96471c16a89a121fe4494004915d025214043e2861d0caa208c73685651ce61bdc29e8e1684ef01dc11c934326a23a9a021c0031db207240218f0c82670e4c1c490008087001c02090c10d1602c40e980290d1e0724001885b0b7a0e2442a88570b86206411c804304ba49dc73d8d671ad23594a3f87e919be212c84389dd0f42277c6a1914d1ab9010e0148239103201040e98da30c6e430434580b10392215442b81331e22010c14781e1224a268449686a70cca1d4492582770f62226a147c0290162072402081d31b46206434781331e22430434580030b7a215442b85c305aa09dc33086e1051e212c94887e922123c5c64f8bf5193a421c4ef9158851f46ac3b58e1c84ef010c11c9343103218dc42a885704ee1874280840721fe268420086a684ef001c42d85bd0b86208c3d085691d4e011c8d7413380060e3c3c182db05f23162058c0291bfa) (ReplayFast.packedGroup 6 0x61328035078a00049ea9499072d00061e2826500020a2c01a82e9072e003406f8b86801b0f141328001051600d41748397033604d49e64001809a00d41e2949704ca078437086d901264d0400084b10cae0c6c3d04001878a00d4370809321660bb485a82652682434c026949703c21d7c143827305aa0a4c09a84af09ce1cdc072831b088a0894059874d0e660d443a5900104521aec8fd889b0c6e4d6c0b081bf100a212c28081a7100614ec0ee80ab00d240a4816901f20563f5c01480fd0002003420386151296271cb25402991ae236c4e289a7005101a62158fd900d2255407e41dd847210ac8138feb03ba01a41788902847341f48359079204a07744839125138e268401440eb8ec603ac11c8d6a81d73e1c11e900a806b0e3c42a88590726216c00182f9006a239c14486550d9e1ef444c80ea8d9f0e3c00182f7078a0e4c01a828921c20be442a88570f66056c3ae889a806b0e3c00182f705f2216c1c9885910aa215c1e286cf006a0ad4157806d0f621d9444d46cf8e860e3c00182f90f060bdc42d885510ae1b3c44d8f811fb61ec43d982090fa6000c42d885904aa55fc10980408fa7053c42a87d320723f4a3e9c1111a551b3e1c7800305ee053c17c885910aa2264367804702ba1ef45de86551fa6097440746cf91321d0c1c7800305ee053c00482f910b2215442b87d3003a056c0a081bf0f7a2ef432a82090fda48ec793848108d61b3c78c91a10fb51fb642a80a71fa61fb23e9c3c50e860e4c40a81bf10321d7c10487d290330ad4702810a902b0e3c00182f705f21eec0b0480f84121fb66948d2b282a349a3edd037033a2e523a1c38f00060be4004885510ae1d0c3d984e511351f4e001885b10b201b40e487610f8709542858a9c8f4301b4157475d80060e4c47382890ebe07823a1c3c50e860e3c00182f910b60e4c42c88550f7a226441b88230eba239c1c382888ebb0e3c00182f7029e0be442d839310aa3f6c3ae820921c2489c098803502c24dbc12e801d04491d763c18855022230e23a1c38f00060be442a88570f62137444d473780360044072473383c609948f790c527d61c3c4349493000d1cbe2ef80cd07b1176642785d912491bf61d894248df70ecc9f1905c8d9743d4a1346a98c9e4402353c8e30241162e2f6858a8a1f1e5428746a589f605fc2b446978fe21fac0204695897e15aa343c5f120b91a0e0658dcf28c9198e1cf893707bd192e2f785cf1176453231fc43520a9181e2b984eb0c0e4ac428743fb84ca0fea31dc265222a0fee15790d107f60a2231ac39d0d06062a316c8f1213255aa309c5330c2614ba2dec8f1213253d485e88648b33176c0ab872e846b1d1c3a0804080c318f403082351766447cb2340918f724f74a7b405d80ba00c4048458b8b9e18220acd4f502b239d22a3c4eb0bda151a0afc77502bd14de422883e8847014469684230cb621ba003c0071e1d148e003932684df001c13744a9800e586a220c0072965103600387a08803001cacb43eb800e35ca1c4c0072b250de600389dc86a3001c6bc4305800e1d0a177c00720cd0b6e003873285b3001ca8c428f800e4a7213bc0072785042e003810a84b3001c987423b800e4e22110c007299d082e00387ec83c3001c740418d800e06320efc0070df9072600391e88387001c39b41ab800e51d20bdc0070df504ce003946c8253001ca0540b1800e4622036c00722f9010e00391508083001c31a402d800e00b2015c12d294900a631d88152c5e4baa004c38f10ae0e240e480090056010c41680b100da010401484410d1e000c12a936102521a52058d291066222c2021c1c9000600ac014868f008201b412a804326be394c22884c11df5010e00481c9000600ac014868f008201b412a838f07120ccc9af80b10086396422884c11e6102c60e48003005600a4347825526be0104739845109823d82021c0030d1e0954220880f060e355c41c804280db01b401580290d1e072400183930712095415789cb016204cc7788e9105361d9479241338f920724014802b088200242b8800310aa215c1c78d3d1a7634e4099820b05f234bc3c8817a82670724014802b0882215469d88571a7a1f2402080090ae204cc40a817b9a6e04e62e985ef2c2a18241b895e482673cbc22b935f1cb102c61c480030d1e0954220838f06663bc478696131e5901b60e4802900561104004868f00060e241c7882d066609547788f0d181a0c1c796404380060e3c17c86b31a7d010601587da807f174c2f7862c806b01349bf402b80521a3c0e480030086097401f816900563f4c42a8d67001215c401a80ef1ac2174c0d581b119bd00d6014868f0392000c021825d008200fca428685001200d409c403f80521a3c0e48003008609740208009006a216c2e385bd0712215c1c7803f00fa13443b287d6808701dc01581c926a2000c1c782f71e1a3b645048ea6805707240148009006a171c2de802b00ee010c4e587650ed649bc09b935f0b3a082405482290a7606fc017804b09a206c405889991206458478a8669089210cc0368ec68163000c2e385bd0b6a170c77084492579010e0e48009107220b40158077008200d442d85c70b7a16d442b85c30162226402187d709a102c60158137038d00ae02081c90052002401a85710d1e000c42a8857071e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x290211cc03b03a6074480790330456412201dca250472074c0ea81d703a200ec2728ad70dc2024c31783e707d2188412a8767113513960e0803b09ca065c512823903aa075c3a194550c4113960e084e50077289411c81d503a20a2401d8a2503a607440988253108a095a01dca250076071a486c3991b991396272889c92171f8496c46638bba198a483c3d7038d240e1a18a3a91ff4f1caa748f782d238d2476c5d30cc523961e8862085e3074c0e882f091b713cc2c992052c06159a029c0530a691c0e27985930bf210f40fa46618cc213744be46618e7e13cc2c983d11e2e045c26c94ef030a05fc47286bf0472506c15a8703005a084c1c5826d081a236c3c0884b008208fc20c876b0cc1236e20685930bf24a443ee84d111b60102472cf172b4e13cc2c985f911ae506a46dc4190b65235e93b8b9091ab1a74047845c91a3019405a92d691730b34a1e48b5928a43023efc7df059e0cd227ac4f5226122c620f84210a23129425185110b95220e00a8011032121de09d830902f121ce23f91f690c70664094949890830ed42f795808c770f2c13282af0436215431d81290332557a31dc85507960994a4c913d0c7520fe1ce91488e670d2c3d042a9879e0aa21bcc35906f116ee2dd87328a8f15cc2a3428580060a12048c5e501210fde2f783f68ed3055c3b4483b832e53b20dec68903791a961c1956085b7465416d419b8bca066a1e9c5fd0d49001e1e980068c3f0f0c30f4829809a1c6a1c2c5e72aed08ee1c2823a904f1c04951482580063b72101c1cb0405207e11493d887230edc971430d90a20c320d9c3910365145e1e6851690330e8caa9437987960de22ebd5ed0bad0b6e3428bd684df0b6c137438d871a54ba40ac3a110c5204e1cc947a901f0e64a3e4389879e0e22401c64d2b391ffe1d494a284430d641104297876e0a5a3f6c64d275108ee1c9823a8fb70b3c3c047d389e61f0e2c8863e8f7b553c4fb896b27ad1eae2e98c1e8f43204c304462f83aa075c42b83c9072d188642a839685d30e7417443878c5e18840ea81d105120e1c56b43d98bbe0f62035c6290c4201aa176c2ed00491d8e2ea8ad08ebb0e74a0647438e122b5a399c5c10992159238bc0bb03391ace1d18d348c6f1a642024633873a177c0d04631aa764b6230ac4bf0ac90eb6aed8980863743d4a8842a38af657aa11cc733075a1e0c11c833d004a1884319880506361efc1ab8a4114f628ec1ce82a32a9513960cb84e486370c6c38b442ba2524c04a1a431b804a2904318831b04720cf45148a65145e0e6c2ea83b10dfa0f74a068a4f1282053c2f3896b2a22297421585850b02291ca438a548857065c01084e515050eb6532874310aa1c5c0cb863721a60eb40eb81d105fa053c272823906ae1ccc215833d0c2a0e6c1ee893b11e2422a31bc637047200941b4842b0d661ccc38b8239067a00940e3831b0eba17543b181071df91d8ea888a5c8ebb264446183dd076228ba3a1c637004a228caf9889c8e6f0a6c80b47338c6e29ca38bc025038118de012863714810c6e0e981d507a20c6a367c4f30b264ad231bc0250c6e0702359c39907362b0a31bca290c621acc11c888706be0cf40e981d10c6e29941cd94791b920f7449c9091145e29b42f58a828d6718c40cb802509ca227c0e981d10c6f1afc09b82568c6b174c3054631804a071a30acac715b20ebc1ce87cd07ba18d449c85a119f51496004894489cb215c1ea90d2885700945204239847257c4abf8483148d10161ee89d9103d08e6af88017003e11149aa4209ab963fb2087c5f101bf0ea4b28403b86ce08e2012c3e70076043c012885501be009431086330076215408787bf1e51043e1f480250076215442b8899021e08bcabf842b15762af45598ab7031f17bcb20410f8c5e188442a87170c6610140c788550d66043c790418f8d662b0a012c1d703a2063c0128363106e0be2012c18f00762154317862103ae074427283612be20be417b86310f06053c012820902222b52272c18f080f18a43108ff6849b18a431086c703a6101c3ff418f80762154117852509ca09341aa818e849b2aec0eb81d105f2093417b44e5807608bc292885515761394317862111321c5c55b86f11e4114961b0957e831f2ae442b8abd10aa18a431981d703a21fec55087cd07d23dd417c82f7265e14940c7422f83a6074478e8ed9045e3bc2272c8570c5218cc2158ad906aa0d8c3fd8ac715a61f3479644b188ee120429a4407802e007c05684e5014d00ee01d8406895f17b4305442b83a607443e1403b83aa007c0eb83970076009600b80250262038a203c1d503ae0e5c1f481d103a63b8caf88a24871f406481d822d1f450c6e08282ae85e3402c7cb822d205d0bb60ea81d715ae480c1cb42e9867e0a1ea4e954c8473074c00b801f03a24c6cabf41dd86be1b0c425419b8f5636d2087caed0de22baa06fca73146a1e4453d40b38a3212d201ac7f50ac100360f28252800f1cf444240018002526409a8b87000300d41e2826521a642cc0068007078a0004006828705fe09949a086550156045c09381be81570ad40c682ae800f0a2c0f7804f000d003601a90b5078a42cc13290c5051207b40068441021e0892034c9bd130d00a6389889a801b099414483c5006a434432c934121a60d448d2807d0571) (ReplayFast.packedGroup 6 0x30c2219c89910c502366608915111e3124448837716d232f465f8a5b2a82328c24789250bc6245c3068987131623c484c895f117e39d48548f430d2203043c687850dc21b8c4b184d3096a256464a83fd0d32117422d808d0865249665f8caf206e0d4c9e4491789a6214a48accc1122a330c66088638bde32fc2e9860b130a261c84888f121324f04a7a897f215231cc0a7886318bd24562e98c4919862264481c3f5197923a61d2965090d70b1c7954465841e11923bbc2cf05091cbe38f82b888cb1194077942a89ff1dec8ab861e86f716842d387b929ee14d437093b68297179c867848f0e26172c3bb94b70296196c891801509fd09fea1286f301aa45bc1bd948b04fd1c761da908d2231051e0a385ac86a30d447f446cb8d964f2a34bc3b1229518be0a384610d4a16b604081908b170d8c000452d81ee1436478909901af0ddc1d585e129ea068c91f813b0072035a24ec3c110a2425484894a112610fce4c28f6284f30d4413c43ef90223d8a1f6c1a7037d0e562ef83c107b23c6c841417986ee1e4403290cb022227a409d8155118205e473a92d511d10df647e89f11e7e54543e481690ef50dde1bb837d124a14340cb83ed12ba215c4a283770ae21c74533837d0b0a0e545218a3d149229441a283af0e5e136c50043ed94ce0ddc1f7891686ef0ddc1bec3ef14e90dde4ae95f3072a0ddc1f788a286ef25744448a6f0a5a0ddc533849d06f90dde1bb83ed14ae162c52443778a5a299c1bb860d1322230c1fc83f28b17257442b850d032e179434b43f394be28f4286839507e318bc77e43ef87de25721bec39d14ce17541f983f1262e0df48a4449d8bda297a1f7c3ef110e29f21f7c3ef0a1a0e544468a4314de12747f48a5129c228c21f7c8570a1a065c53385d507e60fc449c83ef0a5a221c53e884f0b5a17b452f888d14de251424e8a508a5b0e5452143ef94ae299c4a0896b110e29f449d9099215223c4a7a85090c190fb653383ed07de1a642c5845a872b254c542895514fa213c53385d51206215c1ca852d122914364ab8a20872b25741ca8a6712aa29f452b888f0c1a4ac4286439594ce17541f983f112aa29f4427931712ae254c4358a9912a2065c0dd8a1d072a2c9c4b6c94509a60022435ca670baa0fcc1f8895514fa213c98b88570a590e5653385d5072914b653385ed12aa29f44ab895310d6297c5108197128a14b24aac95312a9255e4b6884f12ae29f24b6ca670baa17c4481495d92a62a1248ac95314ce245448b4957834e254c0e0895591162a12492c92514cd254e53385ef0baa0fcc1f894731b2d254653385ed0bde2cea3eec7e50fba00924a7c4f32b5125366ba8220929713e45a142e3857a0d041714949892a1bfc4e847a1a5b213cc30187a11a49251e20a8417046a1e540e4949525b11cee2ff873a926f17f403581b88c6318c4692492f887e4152492c57b14bd245e52b858114e924564478a8492070fc41f985ad21ed21ae542889114dd218e3c18680908b132c2b7480b8b22473a3d0c4cf0add1a5e9a285910d2d1cee442873b1145162e306895d1311040e4bb89890c1903fe08180ff003d0dde2f683ed07e6173ca13858b06ee261c40595f486ef0fcc1f886090f4226141bb85ac8637174c18d897e8f2b1e5489847a187e60fc43d0837d262d1e5627b81aa8b170fcc1f7854521f6162a3c7c43f01510e561f683f107291d0e2a08f3e893b0e7c2ee849c8e3b061c3fa95ac8d2f0fb41f78435092e173483b841100d516663ca85988c7723c49d0452d8a5a294224ec3ed07e21bbc24e923e8c6b23c4aa1450d8bc20fb41f9850d0f1e29d2296c3ed07e214b2314c6ef1e8514b6377852c8b9b17f49f2451783ce1ad412e44e585020722262c71d098912a61c4847da1f21aca14ec3b704020a72238c5dd2c7110361d5866e880f0d141a08c568803319419f8c8a87d70134ac4816087cb129caf643898ba258e21c3c88323d90de699a87b3270d0dbe1b78fa9045a40821b7c22b04623e2a1a8c94112d617bc31a4333820a0aca182c6ef0cc50bc662c815719250bbe36c886a85db19ec41586c4802f005c31d42d9802e218a11ac01704690a3e00b869684ef005c2e6426f802e09ba126c017095108e600b840c845f005c2004221802e0faa105c0170711077e00b851683af005c1bc41d5802e0d420e9c0170609074600b82ee8393005c16c41c3802e0a3a0d5c01704ed042e00b810a82f7005c1104133802e082a094c01703bd02b600b81c8814f005c0e1406b802e06aa021c01702f5010600b81328077005c094402d802e010a012c0170081007e0168017802e007c01d8229015a029c01281d103a614a43b6806a815b02b4012822f007608a40ea81d7108a0dbc12687070381075e01d81d103a604dc29440ad804a00ec114822f06da21140e981d10a52007c01d8229002e02b426d80a6804b0f94203803b0452074c00b801f03ae0bc4199823909ca00941768899112a3e841c380a685e308e41f384e5079a070211cc1d30076074428583e5106e210c2038229002e007c178904b201640bc82980ad08fa11c48118445208e08e44f7806f243a4892203c1d300760744285882b07cb00ec11481d303a2101c285422f807608a4314802507ca2b5c773822e87cb0f94176462f820e071a272c03b1206)) (q (ReplayFast.packedGroup 6 0xa24505838b0f0128261e98a95038e2a8c44a8a0914a928964e687dd144929560df83e71a2d28261b380750c4e02a40f294d104aa0a24388822729d206fc2fe9141152213cc52a43d3952a071c1e98827938e20ac35c86af141200945058269104e534414684cf01b629cc035856a941313e40df81b12399271e1b3825b00fa06fc0d88a93040a1fa450443d3952a071c1b38899111e2a2c41586af154617e450f81bf07ce52c40dc83d3228200344e34aa381c22a8a545ca951516071a551c0db154306fc1f389369517002457381bf128a2a2a54fd3b505212a760f1938521892a6e3bf85ca952b071c44c84e68b9b06fc0d895ac840b44248d3856a80ff0d9c1e3820509e651fc54c81b10b9a56b403f91092a022a5412d4a998bfa06e40c28a9104b62a5e12a8a9583ca02a2548c5fd044e45042b2420586ce22542f48a9103622a4c03980a9008a07944e68289040a0e2c92c4a938362065c004875503ca2772548c3c70bfa0d9c44a88991dfa06e40c28a8b015201140f28291040a200c9854a8b878e17f40dc8efd06ce22548fd875504b6079c884822714a9192e602868718a5087e884943b27f6087ca2092b6811f2a2c546808f1522548462a8c7b18fa192c6384a91988e30f4629864b18a12a3e6a18d691ace192c6ae4a8d98b2327c64e864b19252a2e6058c151842307c608864a950f12e42e54a85988e15fc6214a8386de3e4a53fca6f051a29f6177871494f72fb453bc3f517fd29d66758cd907ea3392539d1ad00f610fc2b54a7198121a1c5f44a6f851a19641444a5394a63022536c9171415287e90a874f1416287a527c77f0bf2473c5278009072d29a66688cd718d223a46564a678bde3012532cc050bde29923bfc5c30efe0e5a532cbff18062fdc4748bee94c315bc41685668f1f18fc3c7905494bf13e43bf94ad004929763ee93e12959269605480751349296605184e694af0604058832a94ab568c4254a53983629461fa8c20936b210c41b86af149e52b44da4a4f8efe15942b4843f2215292e8848843105619fcade856a8d6b1ad4acc4a49875627c4b1e89f68baf1eb42eb86e68cb70bec2ebcd7501d9106e20d865b0bad272643f89c88b4b1694a134a478bce09324e4c827051d0d4e9e4858106a51f962c995ad0b261f944e44a459be6554471e4a439be2554471d46318fea18c2520d4b9052128fe32986c491cb09944724a3d929e43da51dccad0d6631a251aca3517b925262f284f30bf21fac3f8887f103a2524016886e946f55445d74a359776560c5f34a33976e2f64ac18be094632f345d8958317a128be5ee8bd907ea2e92515c1ab138928a60cc93ae944b28242b4945309f2282a511c39d0d2d27164e280db003d24164828b6694430e6434b4a1f84d20a3250ec76d1f1d286e22284e6943312e42a74a178be23612509c4b925b10d2e1a58a1288030304a2e434b880231e41a58c54942b465419d4a13880231aa508c3b5130a529c4c846bd96f245345ba446f8d7a11ba507c5ef0f923aaa504c5b12695101e5048b668803101c200433b858e0cea505c7110e0200924e2c9c5003d28262c08b6e940f174c2e78bda81331fdc3f780988b9b164c2e64a058f5a433a291c2c70fee148a501c81d05151a9e353860c940320e442382fa905f208c41782fa93ff000ca9249fb830a01ac05880be93df31f419f8c6893db453465c49dd835613ec265905493b31ab435b8024939f3044a8249cd887a1f942b548e38c1a238c09149c989e608e43ee84152c11271e0c281b100d627160588492937f1dac14849b58f0200924d9c4bb0b951e0627c878093633e6c82a49af8732563a384c70921a126b666a8581197126ae03c933e93534feca208552934b01e42b549a381620e5a3cdc7910f3632d24cfc729214217aa4caccbb16d2071c046888b132a267c61849a18f92561c159499fa8c2265e2f78cc2932b071c1f4899f00020f9c046889511162da40df8b871976099442a8397132a245c4cb93631986317c2548ca2932f559c952958c932b2654a6990ce932b330c4ca8985132e424471593bf1bf5267e0e3808d112e222c65d89038baa330c4818c48932f26144c3909111e21acc4cb8dea933b53a49f482fe886f078c862829110d24e120a1c1d504261ac421b40238046050c9c7499b848630c20a3c147055d26664138024932f37a49df8dd2932b0e24651437b92ce0dea007d1d5001d263e2ea88de903b1c3c37f802483a31e0c0e894bb103925f62e883f492c703840a5480d8f92203496292d88d271a4c376875a92c31c8c372875692bb19044684471aa8643e423849578746068a4aac5f11ec5254e37094b691a32344931494790ae180c89884f709ea0f544a34951930224ce8e489ce924b22bc454478d8f1a22a2462c5d30c1643d4a1148b387521b2a343c5f1118a1a1a398c7710e6226d4459479f8c821e7c4e38862922f216489e48d1935e22ca1bbc37711a105661bb81588f0f0ddc3c3491586ee558a101c377040522b61bb88ac801f0ddc00748b786ee22da459c377126522a61bb89628c2f0ddc30b486386ee25823c6c37711651e161bb88a888bb099c1104433a3f64d3c1ab931e811b071c65d81bf16d233040468433112232f49189379186110ce0468cc116d2330c2f78433197a174c918860b00d2) (q (ReplayFast.packedGroup 6 0x15bc90b828f092a21e204fc4e7086a17e45c381c707ce50140058a7d1332120c04f80a31406215405f922713922944671910b09f618842b282832a0129460bf80b10b8d280e2fc8b8707ce226c42b89d304aa078c05f8283072e171c88549998016139c53e84350bf22e1c0e394051406266442a81bf07ce061451f828303c6171a51fc75504a61ac48864999886a17e45c383e71136215c4cc8a3f0102094c0f18283072e56cc52749999136215c1f38185263e294412d825313321aec0f18a5e9407002c2738a7d02d210d40e383e7280a54145018437017e058c0f2875508ea0162501c5f91136389c53f8a0304ce0034a6b4a7d886a15ac31f92171f350036006893694071a1c1758c3e9393078c4ce43e58bf60f9c3aa825b23f6079c4e989c904322e1c1f247c5a2121f12167c337066a19fc7fc838b059e280a528c89b0172003698f800c947f442c4e983970506094a4e0c2cf04dd171eadd877f0ac902fe1f38aa1037e099c05f85fd218a171cadd923c829b0a4414681e303ce0e2c0588a5f029926ee0f281dd23ea0a424ccc62504b6094c33d81e303fa0a0c2b59523072d1f6e88687808f8b59843c0474f8fde1f6a36cc8030db21c54445874e8f03096c51f82528d6f096c129865325b51ab6628897f18791a3605882768b8b095cb26910c8b870a441448711071627243c082350aa5039627d80b10efd02e62f480e5231e02e2283cd870c7d133e2fd89d3221257121f2ca5f0add0bce818836f0a0a141c17992e720463e8c118903a86df3e74825823120690bce7c18ff104623fba119d04b20be08cc81a42378caa2a7a116c8591416239a0fac5b10b5e07d2115c22d046e2a0c179822b1f2214147ca42f39f1a14147c44237846e08c480490070a0a4012116d01d05e60dbc1168fa485e7410c8208505207d0bbe2e28a5e811f32cc667958318c5002e0e3800b011e06fc12782dbab4e54d2127c3c504ca16541278adf015249bc0f2912e849f165442381bf108622643aa825b03ca084478b817f1456139a047c1bf049e071c1e385fd0016210c423882d0b2a164c2b888951132223c1778aa90b8602bc04781ab09f60bca047c5fd099e038416d85fd011e15bc27c83e514161a340da8b091519023e73d843d24e6282c9ac808e899f038452082f38982298216dc5fd0e3e133c16d856f1f1e290460d86e105e5170e0e3800b108e0bbc554811301de093c2fe8843107220b42ca85710b8606ac05484fb05a21d5412d8a6103ce133c34589988b8707943aa855781121a9a255d49d199d0bbe127848f038e0f1c2fe8197001616540048843108e164c2b88895111e06e42a7855702fe0614a6f89c5095612b425294d1052202bc16d81ed1f1e2c2454742df80fa01cc12d424f8016165454a41dd83ca0952005c1bf0016045c0e3800b078a17f40dc8efd04ca065c2c5877f234a1c7c1f48895049e175444c888f086a134c8e78a7f104656ec41482df024331a42908c54801706fc0e38895049e17542fe82ef01de077444c888f086a044cacf83d30112002c995828904d227642698a9f0c32088c1f4850b02410f4e2698435032e225444c8aa920aa47ac2d885c3105627742438057048104861e9812111c2262c30585ef1ade55046c142ef837e077417781c71556539412784d30bf2225444c888f078e0fa40dc818525a64cac54f86b70a162942177c1bf049e07740e38aab086a17e4acf84d3112a22644478197078e0fa43e2868f10561adc35689d9239e297c1778f9b0e3e175453e8759137627044b5860b0bde423c66b4a7d994e334452ec471199d1f16a7284d31f1e294232bc4350bf2567c2698623090e20dc41586b70d5a27648e78a5f05de39f2311c241232e195c53e424180a2104c54f42059522096a0eec24f04822aa40ee87e923d507760e3889503ba027c55486c306ce081412a81fd03ce078c31f89cd07ce297a0eec36715521b0c8fd825b04ba01f40f382050fd20f0c0ee87df0b9a1f12120c24f0d86071c1b3889511322aac552809f01462974a7f8241221a081442586250c32188ca8389c529ba050490c87c494bb071c1278aa50146027c55586c306ce095400181e303ce07f40df85fd078e06e40bf8a5d01624e6c42549a3878e4c240bf82d313452aae77e81be954b1b0c1b3825b04ba2a462fc843509a6121c9c984f327ca089c8e7424f838e2a4412780092c3a09942308b87037e29541958ab482cf23f484a88f1213226140b34a7594ea1a1cb158a1695232a9412781c7112a02bc54a84c10bf2567ca028aa9115627342b58a6127ca282c415953914823e3c07081ab15212aa60d881be954f194c3644a518baa0f4c5288c08954b093c00481c71132223c54a85f9091e2a9454994b1289a19f43648dc30ca60a4414580e1095a28a40584aa5838e2a5412783e9139f02bc00481c7170e06fc52a89451dfa06140bf94e5138a3e3c07089ce952746dc9004a918f5629c21e9cd6d1b0211c46bf424f838e093cb0e83d29517099489783fb09260794a18801e944b0f1413290d114de049438a43d384ca3a848d283c50b1600245c381bf0efe17f4add8614849f2a541e989a5049d28261f38396934b01cca9880a90bfa038402594d10e021c440d88a24849f0f4c54a8a09106e20ac357824f14e603844d24a738522) (ReplayFast.packedGroup 6 0x24dc24b89fa80af015c20886230baa222c4d685ef0eca182a3d0c6c70c9b1934aab443b887619ec2b545cd8bf61e4a292d2d326724be203dc1b100f509069c9824125ee465a05bc1c7013e173405780ef0012002c2fc84bb0a4a225c44586cd09ce3b7c2f380b701c228a40d5801f00fa0fa47c787a08a4b173426085f9038e027c057800b07d21eac44d87170ed613543e1903d0a4a01f450e47c391360fa40d894712a72287431347ab838e0fa42e684c70bf2027c0578009001622443c985530d9a139c10f87eb0fe23e3c50587ab14e213042fc8197036225142cf88ab0ace06ac0708a408f43175453a407babee275ca87807b230240f48d693f08ecb26148488705983630242f58c208d8339eca9c94708d1b0fa47c7463f9dfa539c49b45cd813e02bc2e64525a5c21eac29245cd813e071c1f485cd1122225c26a8627143a18c6555821e8a4b14943058987213218c4a1f8d3b0d0e33a2318cd2f0d0e336a313cc1f184211c460945cd813e002c36684e70b9a00245c389450c4d17360e383e90012027c0058197128a167c4e745558aaa12fc2a945259a721a1c673451d83ca544a0a6c81d1135027e0df809f029a071c1f39405001617f40d8851d0a4a1364283c0730152079402282910e0a141a292c51d013e06c42fe814d00e6501400584d9065702a40f2804505221d9c0ee95010655147604f81b1038e053403983e7280a002c28e83310a2f145c05445238fee0cda28bc51706630794022828905220e2ca0183311136085c3878a028a3b053400581c7280a027c2fe81b1059e028c1f38517839213ec240878e859f01cc05481e5008a0a4440182cf29fe0cae8849470859f26ec0ee843d05da51c213bc5f90a2e2e1c004832b0a0d05360df81c70016501404f8277059e136413b8b870012251404f81b1038e17f4a02800b04ee0b3c28b83e7029a141e28387ef0fee09ba283d471066a10f44e0414d813e071ca02800b04ee0b3c5479191112e17544488009036217f428b8b8707ce044c38b81c905a21f2472a825b0ece1aac0a6814f0a0e17bc3058985130e4244478887b06e20682283ccd718d242c466a42d1970e13cc2e69471108a10f428e82d104dd0b3e5c3896d059d0ca65c384f303621f0c292432794161a32167cb8709e60f9c14185f909ce164428384350aca18fc3fa83292a1e188444d428389e606c43e181b10bfa2e1c1f38009017e0c9c29182cf0505148e00487f50d82226a193c1b107ce1d5412d81e503ce085c8c88a03122e0a34193881d05071e8444d40bf8f8a02fca384277813e071ca02800b050609da16fd5b70fb646b48a98625218a56d2141c4d5040b06fc141818d04090a0e1028b870b3e06fc00481870c62226c2f3871329a22772102c4d30b3e081213bc28309b20a0c04f81c7280a002c16f81bf031b2e1c0c385fd07ce10d40898015039213ec45c856f02c6272c3f791fb0fda148a00ac1870bfa0f9c00a81e50eaa094c35886bb140609dc48b881d031a1e4c44d42df837e071ca028283013e275c08cc5fd147e0f9c21a81c909f641542b78e5508fe096a05ec5f90232454c05e8a9a850750140e3800b05060b7a195c07b0362454c81e832b0ece096a16fc1c709ce225c005859f170e002404f83e7280a275c54782df0bd2277216fc5172b6e1c5c3b28a5f0efe1aac16f91528ecb17e42b4892f27c254aa102c7c513ae15ac05fce5504b619ec3c0409f838e081405f8999017e027c00495d0817f2aac0e38a55013e071ca028205017e1d942c8807522b649bc0f289be8ecb13643b245318a624e6a3b2c3e70eca006e054801b15411d9627981e5008a06fc1488767153102fe102809f038e002c05f447780ea01e49f240bf817e1644273446b808a00440f289d3052256e454f40bf89e602fc022878f00ea02a48e78435242e21e4a6f847722ee51ba05fc4e708d6028c05f4205813e0814573896c840b2aac10246c18bca1fbc3fb881d0f0221bc19382690059081604f81c7280a002c3b285910b661b0410245b38b2213cc10291cf0d621aec23a921710f212542d9828f005a3e023b2c1c7280a139c547876d0eca17e412d910909a2125c5504a919cea3142547c01103ca1d545e58252951b00440f287db0eaa19fc1294a858bf64c9412d8a839fba1e02009c013001a478a04fcaab013d1a562fc87930fea1a52313c00b038e2a8c2cf9505150a535c34385cf196a1614649409f813e071c54186271333120423580a3154602fa313ca83013e071ca02800b1546167c313870b0eda53444cc80be8c4f2a8c52a96330c4e0794a6895910e2653a444d861d0b852a0e04f84d3150528fe00881e5147d2a0e04f84d5013e501400587c50bf252c435b92170d0a1f6c040947094a339d44ab8d00813f2aac04f4a03871609a419a874f8fde0092102c2050ea90a0e27388970eda145c38b861d04b6085c13784f90e9d027e0058283013e12042cf409f838e501404f876d05061d941f384d9133217e47cd8a990ace478cb19499988d601e48848a968507027c3b2876d280a002c12d91091c5a17e42688f9b247a089c2b3409f970e071c1f394050016139c21a809f1396120423f875504b647ec0f281e70506226c52a8081221a1894a3386851346537c885828510dd0a0e27384350bf2274c040821914be)))) (q (q (ReplayFast.packedGroup 6 0x17a205cc07301520e2c05887d309f650f421a856f0f1e058c72a8485293d01fe0e385fd007a0034a0281b1023202fa02dc05b01460b3a02dca3f017d003601e81c7001a17f477e83e900fe2a841e381b902fe065c02d888b0c42188c24b8879016e48541f589c905a501fe28e807e80b70f1c2fe81b9030a05fc1f48efd032e226c42b839700b62a84311849710f21d1c36c8e8f0e361dfc3bc80b9039212c405441c98b662a1202dc51d002500360e383c70bfa06e40c2817f07d23bf401e826901620034445805a80ff28fc546405b83ca016c1139109221a1f5c208867f0ea9016e0f28a5904a500362fe81b902fe061405882671dfa226c235800c807b071c1b3803d036201fc3f4920724b20e2c166805a83570fd45ad405b838e0f1c0d888950bfa002c8f581c903ca14743aa88432b5a15a45ae8b7116ce241469184e900b501fe0e3807f007a06c444a85fd032e044c1b781ab232213ec1448a610006132c21a85e90152164c14589c680ff0e4c1c5803d036222542fe819702260dbc0d584fb287a298426584350bd2147c03f828b905656b201ec3c7112a223c2fe81b91dfa06141b78aa1078e17f40dc818502fe02c477e8197092e21e401e921511ce0a2c0f189a286df22541b381e506de292c88687550c32011454f44119f36159424084e686df079412981dd008a1ae454f42e5a2a646b414442b999b633741718ce083c30d848fd41c38786245a0ccd4710aca05a42b895ea829b17ec2c3412987d23bf40c39637033204a40a64199843a148a090c5d11ddd04561e28265234a2a8c0dc818515160892014c3c50052239c132819905ca0e5c090877f086a04520ccc02921a20384132828b29520f140cc81fd03c2070c39f874b08c2226c523942c82430e5c4a282e50b3e0482014c70b005104562fc8411022a442c2b7877d23320dbc15c404d8dc2453a005c04d04ca06fc16d8f17001606140bf9591145510462fc91a508c21d2cad792610add0dbe88593f50add086e10d8460824317e4527877f0efa56cc3fd843d0acd002e02681c707d200045c3836f0bf20f14132800b29de0b6c08b95a71c7e226c3bf871f10aa56ec25d91cf0ae216442ea860d130e23c4240847f0eaa079431180c1082214bc0d281208a5f18344c388f10baa28eca358c70882318344c388f10822290a25dc04d29de139a208c52118f10dbe02682651a1a06fa0f8c54d03e102de42a80b685631fd430f42238d2a29f205bc5e52689027e6098c1b2a82307a02bcfdd0f41013600580b709b2015c44d8855009a071c1f4809f170e088c27985910fa617948e79345044e125c115c1bf0b2213cc8e787d309b210d40c2806b0802104411584868447002c05b84d900ae226c02681c707ce0fa404f836f037e21545c3807b09a6136421a85f90016044c2ea82b1097615c4240847f0c1a3e3c4c3898b2a7206d411188f1117e108c2b794670b6221bc37093ef194e28ec2548c628977136421a90550ad616c427c95390fee100440e8f8f25fe21ba158c5d509b20ac21b7c0b700ae01340e383e707d2027c0df84d900164c2477e85d5030a0ac610f84011f1e11fc25d836f18a6311c1588c3e86df0dbc2c089ad0a4b0fd465944bb8baa108e66a8c4f07ea333202bc1c71116215c05b84d309b210d42fc804d07ce0fa404f8b8700ae13cc2c887d3239e01ec113887f10f2537c24a91b3051e14942078f8f04574bfc2974057838e222c05b84d30bf201341f383e9013e002c7138057084603bc2638793045612ec5f68c3f0772285a25dc687103e2fc2211c4bb013e02dc0e383e907ce0134445805709a6389c26c85f90016153430689871316426445f855308461fd43c9936f0e3e1ab434390cd17fd154e55584d90bf2087ca788f8f08fe3f7436386532c5915362c094d70d0e311a25dc09f016e071c1f483e7009a222c02b84d31c4e002c115442389b2087c53e848108fe3e3a115cc4f0d0e30020f8d4d70d0e313a02bcb8710ae134c26c85f90016071c2f482410456131c25d8113021a154c51485cb003e54e43f8854d08023e3c36386a903e2015a115c4d309b217e46928efd030a087c2008f8f1fba1b1c329847f0c9e015e11580568803120c995850a80af32846599541196d013e60f93c91829013604f804f016e0134077809f001606c43e987c30aae002c04f80b7009a06c43e987c30c1a261484884d90e0a002c04f80b7009a06c43e987c309b2071c4e58b870976131c26984350bf203bc44585530bd209043f885cb0a9a121c36384010c99013604f804f016e013426984d9038e0f9c1f4809f001639149848049008a011c292828929d2015c445884480af4ecc25887c30c1a261c6098635183d013604f804d009f1754538404d970e02dc26984d9038e0f9c04f800b2612015c3d581c707ce4c240c2817f1dfa17e45c3843507d2013449b80b1092e21e490b91cf0b6213cc3bf804f090e1fb44f0404f88460902026c04d00a2013c24387ef108b175452947ef87ce222c7ee86c70c9e14d43e1860d130e527460f47c3abaa307202bc1c707ce4c245c380b709a6136404f800b0c46015c3d5c57113961644306898521221c142ac888b0aa617a450c4057816e134c26c84350bf2027c00581c72a0a015c243864d0d8e278433d87659f36473a311d30902fe) (q (ReplayFast.packedGroup 6 0x2c0cb82db022e569c08a824f120a058c27384351d4e171a039c1c7001a0994005888f1a1a504401a888b080e2dbc0779179140e18344c3909900fa285c1b883b910ca2f02023c5f9221201cc82a401196de51ac5af400d8022071c00680bb09b202bc0f18361008e02a403b876d04a9011684c80b8802306fc0228011030e1f4c0e3800d008a22641e385fd00220fa403f8efd030e002c44b889116e61754b0286c1066e1f24a61807b174e2ea43c88b9e80ff061c3e98efd030e17f428382768023003426c81c7078e004403f800d11320dac00580af143a2d5a008d405031a002c0e3800d11222dcc07585d51b6258543e4804509e6202c38f81c7001a17f40228899021a4424a3889d7030a134424b876b15422a3c0f28010821b00241e385fd11321ad40d581b10226043419582d1151e007a0d5c5fd03721db40ee963304b506360e3800d0016226426c960482732f945ee8bbb05c62f0a075c3bb01d501fea1d807e82330eac365409996f651ac5bb4057858e4604a5680b103120262022c045001a536c02b80bb0019026604c936e80fb1af45be4057801a1db400581c7001a225c5038899080e015c5b98b6f22f201ec3e4861d07d238b4838908480f7530c09c8ba8808b071c00688991c5a071c44b889900160fa403d81e30176011403b84d90152011e02394e92a3d011600581c71132225c03d80bb07d201f435a87670d5609bc27c94cb248a0114076878e80f7101c03d407d880e0fa412a81e300f718745b7890502c645e47f94057838e2244006c07d001a01ec02b84f3170e02f444d8855128a139c3e98591221e473a05ec21f0bf239ec3c98685290a053205cd3ed211d015e03d8b87038e0fa403e800d001617e402b889b10aa251405c80bd1f1e142c0578119265502f65c3889b016e125c2f283e904561b3205ccb8917022e144be8b8c80af17e40e383e707d202e405e8f8f015e015c08cc59108ed02f62fc86cd1fba1b1c3e985910fda1934207864f105214d205cc00b16ad01fe77e95470c7d015e995927100ae142a03dc0b903fe01f405e889b10aa01fc0058407170e071c1f383e9001a18c4077807b036a134c5ea8a2f0c1a261c4789551176e2e7c4cf8bba817301f405e889b017201fc0058407170e071c1f383e9001a046445281c7001a01f41f483e7170e002c203807f017202f444d8119090608ca08cc8551f1e46d423f8f8f086a58b432986c7087619ec03d8764817b17e405c800b00fa101c0e3800d1116281c05e821f0f261fd438f8685290a1dec5b7860d130e262c84c88bf219a2edc4bf8be0817b071c44585f9017201fc005807d080e0f9c1f4800d017a22941f383e902324c1c2004119aa6e154c11140bd9f1e3f7436386530fda193c5b79179071d02e6005800d16ad01fe005807d080e071c1f4800d0d9a02bc2cf8a8916ad01f600685f9017a1c0c05c859309e6071c447800b07d22e1c2ea81bf00fa1f4c8e78185105601fc2008f8e817b002c00681c716ae17e405e8595086a567c1f483e7037e04647228049008a0a241c5826924b2276410f850a823306fc5c381c707ce0fa4005800d111e22545038b57017a16541e98aab09a6087c32b824105e628ba075c3bf174103963948642817b002c0e38895140e223c0068d2300fe002405785f9112a0fa41f38b87017a01ec0728ac12a7239ec0da80eb0ade241451993a514624e1c5e9869d1f0903967c788432c5a273455340bd815e223c555821f0bf23e3c549882b108658b432986c9087a49aa05cd48511b501fe5c48b8107ea2e3203ec009128a139a039d1092c1d006e42d8db2801b006c269800c8037006c00681c700fe01ccafb9329001201f41ad8b87128a0812039c07d07860d6c0d880b900e60cc405440b98652081203ec3c306b602e405e807d042e40f48d682e5141652643bb40bd955249ca05cc7e90362496419b87df07160b3403e82172b220c9a03fc01b00fe071c1f48207017254c42fe82ce817301fc00d81c707d201cc006800b111e22544d2859324de20e42ea8b73153a06ac519407f8012006c00681c707d20f9c03f87c5151a02e403e8e550fb611e433f82df03c217f40d880e50add02e61f383e90012016c12987811136078c8678b8729a901fe0e383e70012006c03f807d2212292c5c3875503c2079407280b90b5e17f405e40b993ae298203fc1c707d2006c006825b1086209a00dc00d09a62aac00d800d221201fc98e939080ff01fc00d9109001a071c9c886851546287a03fc1c707ce501400d9109001a223c2fd932513a60f9410c86c51546193200dcaab0035016e2fd805a8037501400681c707ce01fc05c8049003502e62fc825501724dec8678119113620ac5518a7282334dec55185c280ff17e412d807f017310f433c94b080ff096c12981e705da078c0f285f90f020bbc42185690aca020c4e281fd02fe26d202dc25b111e2a0a01ecaa9066d00562fc888b0fea484c53f4011a67a0a42006c1bf038e0f1c01e800d00b60d6c0c38011002a01cc28b4015838e016c1ad800d007a0a0c0c684e68023016c0c381c706b6003401e83c7032e0044198801509cd016e006803d038e0f1c2fe8197280a06c402d919100fe01cc05480b9051a0a2453790c50efe000c142811910da26ca08cc7150c561b6c1698a290fa6) (ReplayFast.packedGroup 6 0x23c46598c9922de55441ff80b918c6106c82b42db84de314c668826f04ee0b6c00981bb0a760b8a0ccc3bd03310b968b78d9a85c718344c488bd131622fc4c388f10bca174464f8423180a2a0434c83bd28b657ac07c80f71a2a1b8443794f70f0631a440d882112ae5434069887702a2003a16dc26f05b6334216fc5f9058212dc21f85270b950b6e306898b12be261c47882770b3e004c0dd85f904de174464f8423180a314c65c86990be20ef4a2d95eb07de554405c83ff08b603bc0b48c69084a26c420d9471236e0bb484042c1ac1e415213bc4d904de09dc26d800b058217443258b7284ef004c13781bb001609dc160c5ef0ba2182c4c388f105820fd403f42c18ba2182c4c388f10582518461a42778ba22dcc13b8c3b05a7515ca3088f50b4e25a425086f319a10ae615c8c1c85a345bc67c42c3a12242542fc94592a2a0b0c79f42cf8bde182c4c290950bf2516489095150587170447b42c1a2de2e5a145c5d10bde182c4c388f1050e0fd41f78cec850f45bc67a4283837629da13cc041168509de06680d5173909c61df8bec84df222c009424fa51e326c2c08c92840b17b41024241832e251a119c3d7098908ae1e19180844f216427a4223864a56ba10fc00b1329081e1d5862c840b173c30341b3872606ca0f0c3a70d0507268b78c3a831b1bbcad0416587ea329a089cc6907ea318a05ccc3507ea30ea050c13b06ed024637788ec8027004c0e0407d89b612fca384053971e2e8c05c8baa8027071c089809100a6004c628839f188a314c2f7965109ba3132009c1071dfa06340838c5109ba34941ea8efd00fa188c6228c3f189a0ebc3778165067a0d0c0098c0880a7014c089809109ba1754050810d0762577c47686ef1859043665386fd1869028661c86fd1955014e02980910baa044c050810d09ba09e4668410d87620fd447686ef1959028666b83f5011f13746674053820e0f5403e86230122175408983b11dfa02841cf808f18de043444687e11216329c38f8fe924ba1d7449f89410f0622fc4b587590c1a1a3c2b885091096136c650833d00a60a1a047c1130142041c1ea807d0c463bf4048810d111a1f84485871f0e821d1cad28c77011e13cc2c98239239e014c0e482e918c507262c9935928ee106411a40539fa2014a047c08f03da072430684db2c49072625589868143041c1ea807d0c4600bc692818502260ec477e809119560e740e4888d1216333c38f83df127e22fc3ac868f09b6327434e8c1f03ca02842e241c9820e3bf463d8d2502d20f541d8873b19a61f241fc834509ba24e449f83d9199e24a445f80c706320c5c349896105860b041014113822631020dac8c528461bdc2d393b88227044c0e34163990232344628c288227058c0488e090226323a0b1c16301222234485871f1902323464483ab2111058e0e38091021b1374451409182c6024408681b5038e041c77e81c918a5077616480dd02c107262f78c45187e17541ce860b130e264447888c300fe420caa589af01820cf41a18c3d18121eb454e41b582c6024408681c7020e3bf46e48c53189e30fc2ea87cd2c2d058e0e38091021a058c1ce85d51b9a0e741d8875d07be053c4a0819b12d632e4306857f0355058e0838efd0122043426e85d50846058c1fc8939128242444b593bf0c1a16140d5c4db193d058e63e85ef1445024604881c702c604320c6cc23188a578c61f4163820e3bf44438c4f187e0fe44a0896b0c1a161426d8c428123071c0868163020e34940bf8efd110e065c0c685e5016e006c24b82710bca13cc1ea8887032e0e7409c8091029e25044b5860d0ae214cc3dc8530831b0e74048894112d6183494784db18561bf46484091876202441ee8c27068a30da0b1c163032e02dc4a48a1282c7041c77e83b1110e0e7409c814f01d60d2c1ee894112d6183494784db05e104e61d8875c821b04346204129991e30a4093c5d1022b17bc408860a821b04340e38c81191e1744089c3f509ba3222086c10d188103ae03e83d5020e188c0f680ea821b22246408c89021a090c614410d87aa221c2fe81c700fa041c6928efd0c464c94635810d06960da400993ab181d004e0508012821b01f41ea81070c4607b4144829104d21c3c147886925b2252c11a40eb85120a441c5886905f902e62f788c4815f314404cc629189902461d8939c80ff45bc611407d87aa037406c8127126d01ee379875680ef30dc9df8c2680e74d643d8802480c317e405b93d280a3115c030402984aa4cec12d400d809a0f1413289170251002e005800d29de06fa005c00b038e00341e282650052162c000835506c2530444d88550b6e1b8404990bf05ce0242026c093009a5262014c00d038e002c0df85f909e60f14132819705b6045c9bc8f172b4e38fc1f481150e961d14014889b016e00b42f2849710de184c49b870f0b22079428e86c504b900a623083e9032e13cc1e28265112a164c11c8a250c2620a42da85352b76171c02889e31095002e0e3800d04ca002c039858b00020d541b0840729822ad40148bd500ee2dca039c073037d01de777809880e7002c03b840700e60034ad38e3f0baa04e438f860d0a42261c5d69585177d01de03981c7001a0f14132800b112a281c5b985ef00ee182c4c28987220e426403e4077838e17e400683c504ca))) (q (ReplayFast.packedGroup 6 0x404a2b8076813317e4b02840716e610d427983bf141e1592043c0850026224400a80b90131021603d8013112200542e88085010e07c434384f300fa30148e783bf141d021eb02840716aa474c5b940858026224400a800b017217440428687010e2faa03dc0131122005405c857100f60266306898711e2002c2e88099017e515c82c40bf8c1a262c470898711e21744a6187c90202515c05f4101830e3bf43bd80ef257218d42548d92817f17442388d9928d636f204cc00b1731021e4ed8c02810b005400580b9173101ee00a81be80b7299c3054057886a0b0a00ac4db002901164488c52802b004c0228057002602e400a8045113231442e885f10c16261c84c809880af06ec5f640458026005444780b90ba2011426e80570506016a02bc5d10be2182c4c3909900ae33443148cd680af17c430589850ae20fd44a79624808b004c00a80b90c1a261c26e8057008a426444781bb00f5011600a8013010a0d8c02b84dd0c1a02e42e883f5130e06ec68d80450515021602b84dd0026005405c888f0376299202bc4dd00ae004c00a888f017202141b1860d130e021c2e883f50c1a261c84c82e9008a333a042c5f114d217441de8a172c1a0fd4a6180bf061e31da02dc1bb1809015e00980b9002a06ec44c860d130e23c44478009010a29943f4835d07864dbc0c08189058e06ec447805b29560b6401d8a9f03da015a042c01500260f0c3f4835d0ba258340b48335057649cc3bd83bd142e03bc30685f1017222644c388f1111e02fc04286cf1489021619a82cd071618344c39099284602146dd88e91b2902162fc8085026a29fa042ce7b010a00ec080828903ca007a05fc60d130a21441fa8db1053224c41d58cce817b300ca118bea810f335c84c9423008a30ea03ecc010b0a2fd200ac4dd002901ee68f86291a39016e14582d0802b02e4009889b002a15c4127805b0d9a579c03d89a9017d01ee27985fb0fea18542e6405b802a02e42b8824f0026016c44d887f0bf615c412784f30c29016e279889b07921734267889b07920fa41584015802606ec00a401d8d0a521200ac0b91136016c43f871f003a09dc279860d130e42642fd85d10026131c25f807d017a021c0c48181015e066403d803b07d20052043c89b0bf61b343068987213217448f191ed059e06643468ce90c52339202dc0b91136004c00e85cd13521b34306898721321744043812f06d6016a097cc1d181625fc60f408785b602e444d801d04ee004c2e689a907d20f242fd888505c604bc09b85550ab213441408087092a125c147801f025b1eec0ae8e42817f0fa402dc1371f1d007600981bb0039011e0f1803b299608dc54e401d802609dc27980b9113617ec00485d1008e1554167801d0e3e21fc0cc807b0aaa13cc0a684b910fe0f242fd83e9026e04d402d8a8504460204293854f0a2a144c28d918d046a295c0f3805880f718344c588bf130e23c4143807b17d5007600980b904ee0ae444d84f3008e15541e485fb001222142ac83e9079217ec44287f10b9a02fc2688495051e200c00e81e7026a0a4200ec3c9003a221205fc12d017d0076097813709a21f6c2e48495092e00748d442b9913613cc0238555079217ec0048361057204bc09b82c10c1a262c45f8987213217ec2e6888509a21fac3f88495004a1eec91d88031cee1a3c17382e885df18a461c42e9986a508c66742e78eb60b7e37786f318710b0625c814d044602042939060808f18344c39099113617ec02380af05c621fc30a42b987920d84158c13700b5011e2fd8047058212fc2e642778026167c0dd82770d9a18344c388f10172226c2fd85d1059e0b7c15882e710fe1d1c26384bf00fa52140b4960d14a203041f48137002a2a2415c42e78b9a26a417142b18026167c05c85e90bf600242e8841b056226a4171887f0b7612fc03e8a2902d2338cb068b831a12341c1a98d0a85bf004c05c859f03760b3c306898711360b9c2e8869502d2583416f42e7802602e42cf81bb04ee0b3c36685e90c1a262c45f898711e2226c2fd80090ba226a4171871f10fe16ec25f807d145205a48f18ce32c1a10741438b8300f633ba171c12f1fc50ac61e487f50b9a0ac41aa936f0e8e521213bc2e3002602e42f4860d130e174416d859f113617ec004827710fe12fc03e856502d213e4b06823503ce5274601427787d209da171c59f017218344c3889b0ba20b6c16f83bd2c1a285c0b485fb0d2a0b8c43f807c85c703bc831910913610b7e84c88f1050e18a41218cf684ef0f24097813700b609dc16f42db81720b3e3068987213202ba13bc5cd0f8a3e6a137cc430b0a313a05cc013112e02e209fcc9f0afe32e205cc013112a09dc13785d1002602e427381bb027e327c2c28422827f093c2b885ef0c1626144a78a7a817309dc27380b90ba20b6c00981bb027e2ffc2f285ef0c12261442a82c305c6253a09fc5d103760fd45f685d107ea17bc3048985212a214408d853b22420b3ca8a9129087a10fc03282e909120b9c09f931685d3149c05b42e78bca14042e88609130e259c2448495262e00b43b9886f09e21b8446e92cd09410b8e21f85270aa102e613b82db002606ec13780b9189a17442f786091316257c621842317da311c1ff8699059e109422d40b985b609dc2cf826f0ba20fd42f78609130e) (q (ReplayFast.packedGroup 6 0xf340cb862104ce52b4016418d858a218a01ac3650069062e22e920682f31c1c1ac86dd21ca4e120b1c8bd2825035e3bd861f07c202048dc8d028173045c3178f16808b083c4d095be806b078c54e802705fd00b61ac87ad295635d4053822126dd004e2ea802d008a320405c800b185a0e6c06b801302c6590c01a4163abe6035a05cc5d501ae00b40228c8100260e740b188871952590c5fb81051dfa31bc1fc894112d602e4306416389ba035c0228f0b0025035e0168045190232b41da80d700162d944c78c2c81af00b465685d5005a0114640839d002600b40228c8102c631bc06b8bf700ae4fdc61640d7805a011464085ef01ad058e009802d008a3204ad3964317ed035e508860a8133174caef4035806a2fda022c02d0132002c6168b6502c632b402280d7194d02660168179185a058c0dd8bf70be232b40228ca72c8202620bcc02d02c6004ca078cac82c700b42f78163001601ea0b1c02d002606ec5fb83c1023617bc52682930baa3bbc3058a17185a26144c383a7212a23c40d081a32a2a00e40504129a196277c84a951502f244a2022c89900890456393860c808b22440168cad0bde0114005802d00f730b4a308b64808b06ec44b8891005a32b4654802d17ee0f042f88cab0baa004c3059617130e1f3484c8c6f287e316c4c3898506aa56ac0228d0e80af0f440828d17030a05fc77e82650076188c6788ab4805b00b402b801300f6578401a407b825200b403d8115019e17441698129005a021c08a412980f6015c00995a7005a002c2e88c35184e30ec1dd85ef0712585c4c387cd213230dc00581c7112a079a03dc01300ae00b40948115019e01ec0e388971ffa0fba08ac5d1022a2dca094d5a7001630ec1c489852122586403b402d80ae004c1e881051a2e06140bf81690bfa06ec77e85d109ba058c09494490ac21d3478587c90fe2158c2ac855f09b61344a6f8495051e062c0c688110c1a093c016948110dd063661a8c27186e30ac1ce83af068a161431b418b9852322c63f85850cbd04a62e881290316204430585ef04fe33420c5cc2718760e741d7852110a217bc7d5871f0c160ad44c3899104be230c1c083030315058ea07911502c61c7c647852118d5058e132911500760894157871f218a07fc5578c69101e31f2051c3af060900d62fe8f17006a15843a6811710f205fc0c285630ab2157c2738495092e007c14780a311ae0ada051c41301461aec243407d84560a9c33a405b8ebe093202bc1c1037e015c02d807d024f222c601407d80ae016c4488bff024e2fac447809b13d225ac03e860c824f004ca07805b80ae30142f7805b00162d54a308bea80b7015c602801302c6016c02b812717d5016e44a8c051802016c4c29091277e04bc5f841638026015c60285ef1806174430588c5130e26f45f54057837e015c0f281f10026088c0b188870ba217c430589911186261c4788985212a06641f78c290c1e0d3c4ea8c0707f2574c0b4833d184e03bcab441638ba217c430589911186261c84c816305d2130c0c68c388447088c02b41f18be2088c44585d10c16261c84c81f08447503c00941e580ae22440e04199a2de30da0aad16f1869015e0e081e50be217440aa800b0c16015c4c3898b19a22dcc61d896711c222fc0cc405783ca05542f885d10c16015c4c241558be205547b1898711e207242f881550026088c2c5889514d1088e00982650be205546688f63130e426447883c50ba218a466b812f18fa0ee41758a1702d203bc8d2822309f208dc3ba877d283e188211bc5f90ade15a421f84c923fe0b6405b422388c246943428265078a0fec40e80c112ae31a42db800082ab25544c28013130e42644788223112a0f14883826521224254894951502361744149916f1e7e1f240b48a2700ee1dec61289572a1a05540a8837684470f1488382650be207c617481e787de0bba0f2c4dd037d06d639c8cf28333033c37984a1023e1d5c24480ef0e3e21e202bc05709cd062629c936880fb136c03e405b8ba2016a052c35f041e0294ab64181808609320b2c3592699053637993ee826b04d4384412f8212005a080c355000102fe883953c80a70f14132944a802b45bc06a8dce8027005462285d500a6002c00a801316ca30b405f8ca707ea32b406bd231013102fe00a8053001630b45b28013112232b4043c5ef28c1014e00a8c450baa004c0dd801517ee014c0098015195a223c65480870173161426d8c90810f004c0298015195a021c04cc88b1955021e2f88609130e426447895cf01f203dcb06801509ba329c526811b0136035a029c5d509ba00540b2404586aa21aa00ac0b9008a014c00a80cf18a201ee2e881b4802b014c02280150172092c5d44053808a00540058c22808b02e400a804500a601ec4ed8243199d01ee029800b00f630e2042cc370b0230ba03dd5411869014e029824b16e1014e0058b58808b01ec009804500f6005400580b910e217bc0298085118a3142042c4711b11014e0298ba880f7005400580b9002601ec4478085010e30ec4ed8cd6810f02e400a807b0026223c042800b0712261c478960b1a6902165b9800b0ba217bc305898711e245bc5ac407b802a002c05c85d10026224403d8085010e026405f84d91ab102fe2e883bf0712585c4c2898713161f2484888f111c2) (ReplayFast.packedGroup 6 0xec41ef893b11e2420cb1482f101310c3e0a780c1061b0904a7141a98f7206a4450430b89aa004a182c85512c50a361a1828c83c309840f043038bda0232102c1e305ee4f9c0a7878304090bce2698c2a8133335c04c8c3a85e317bc1a8871d073630e216bc7b3297d0b2e2ea883e84d331d466587d919750866a4d90a283ef1f1c0fb41dd874a213c16b41cd80aa107a098c14122fd02c6a7b87b90bca180c0f190c507160bf40ae815b01624c1c2198fdd039a10e423f82f08077078c1b08437133a037409882c9007504c61b0843703c64f9c9f587a70f6e09a4012813126ea502204ed0c506ca199c0ee93e680770584a7b87b9086e4f9c01d82cb013a207410c940881271ee4a7b82f90dc2024c14242ef842604240ea82b285b7041c98442c586aa0b1c5de86c72a9219ec30f42bfabba22820fbd0b703ee12d2150c4d700190a7e1c582cb01550a361da899284fb21a42d141a5834a25cc3b442718bca21bc162826384d21b7a00ec3cf22724dbc00e8884846b1e1440041ff91f6490a0e7c48b0e461b9413186d6839b3f7417986c4833713ac2bb859882ef07340e7893081f30f0413840cf8f220e9447f40c78fb231e205fc7290a05028661f87d91891014e61b87cb1861005666987cb1981003e1d585bc801b0034063800f29de003400a80c7001e225c6648ca50bba014c5b5819d18c209941e28bfd1122332c05f80ce801f00540068ca50142332407c80cf03762dac0ce800f18c103e665280a11992312c00a800d17fa03e45b5889119964cdc31a88fc81f3137400640eba7920562067c899198d031e6198ca50142092c66440a1802a225c00640278736483200ac8090019003e2ee897f13d22304359400d8142003c44a800f194a0284663802716d60674630888b1996214400a80c718960f14132804d0c420aec0678bfd001a31d41dd834107461accab288ee801b0284652800f004e2dac4458ccb002a031c625804d019e2ff41e282650c42003405c40cf878a09940ce8c61220e23bc35940c7801e331c050802716d6222c6658cc52a522ff41e38729077e06746308ca507d21acc47790ef2122413ca9390932afa32ec0c38c74802b003c6628cc7004e2dac652819d18c230cc37980cf018e3064050888b19960e840758c4b07d203a42ef83e3002a3f14077825f06823a8463a40eb819e1bcc1818918818f4fbc48f827c804f003c0dd80a1001e32945fe8cc7198a031c619888b1996009c1e28109002e31d48d18c6101a70fa4000402799960f042fb85df198e331462594370e5227c44f989f513ee1f8c478892b124622fc4808169225203e407b80d318c20fa41f380eb18ea1f341c88c19086e009c4e440eb858e19d40ff829f04be0dd431081a301825262069c8f10e5221442ef8a63074654344ab8915018226e437086ed0dca0a34348825f0c2e0afc1c040c78de60e9c121916f002a312c477825f078a042415a874d220e332a007c1c7194a3314050830501d6003c0e04057828e1882007cc87110e332c1da8107073a177c1ef89391276424447890830c66034c063800f1896015c00b82da801f053c643839d110e332c1da83df127623c449c8929124242440d38a630e5253cc65d83f1033631d4658830d2aa2054c1bf8c610f5a199c60c942104020a841898065001e05da075c305194a331405081c1190e0e7466380eb19960ed48468c87076a4fcc65d805707e255c462540eb87aa321c1ce85df198e503c62583b107be24ec49f88f1117e420c31980c1029e08d40758cbb05de1b84a7b94cb1962306418585770d364334a5e840485df0bbc6634235873a503c62583b107be24ec478893f117e24e44948107261205a4301885518c2554465885e505de1b8443787a50f6a08d496c87c92b76260c13482c518e90c166628ca5186609fc64343038b4241a2179c70f0c9e21ba178c869257e2072174c74b0d16130415940a391063c5a050cca519920ba40518cc9194a3314aa08b6b05e2332caaa954101410bc6051888f1992331465286292a822dac4f388bf198e32946648cc50dde0bbe68a84db192d0ba61258c3281430a9405042e7849630ea167c0cd059d0b461258c34859f03545ac40a18bee1bbc1d586291cd2435c4ef89e901a628b484a88c12a2a44a405094f4814733241688c87198a329416789eb11863fa4625928b014631d2171c13b02b10b466658cc51992321c1688ca485b732ec7918c7485b33304169ccd72a5a31ea168c6ef076a198a167ccc51992229c64341d1867a0742162c7a50f6a082a161c35b045d085e16381f1042d0b06a7b87b90dba0be414290e4857317943dc90dc856317bca2f418d90a20efca6189350fa21f540c642a793fe0a3e135801e83170d6443540a7832e0f341ac82c7280e35d417c94ad295627fc053818a8517180c003873d020a0ccc1978d24850f0f540a38d2485070f540cb885704ca525c08290b51a4a16b415741bd837a4e0213bc1f106aa4c52126c1f106aa4b7a11bc3711a6908be1e484648447042410782b683cf0b1c1e7835703cd03fe16387b901fe0bf210bd09911e24daa0f8c1e303e103fe0ae815b044203fc69241f190ae1c1c13383cf058e065ca5681ef03da04cc11092d9142a34920f3d3e700821fcc10b913883cb1c3c43486ff045e4c44105402d858e))))) (q (q (q (ReplayFast.packedGroup 6 0x31e49e48c70809f013c60e402d805a00d403881bb09ba17bc64485eb13ee25ac26b8f631901021e7918c6a80e306ec647402d806a01c4045802d010e029c44b8b60814f17bc00980a7043e03cea308c30814f00b4053857b023e03341c4898b11c203ca08fcca9112a3202053c02d0bde1754a6186090f96262c47080a7019a03ce09180890e2d021e01685ef002602340438b6116ca0fcc848952711322dba043c0870af60afc23880a79952226464040878ea20efc00985d51b62530c395872d0fa2021c64688990029021e2f785d50c12261c47894632a86021a016c3bf0bde004c2ea83f516da32f405394612c2e30d43ec87cb18ee00b466640a7994e29745b6408b802617545b98cad191e330c2f6860b130e23c4aa18cd7112e2dcc6568013198617b42ea860b130e23c488b814f2a86335c4c588bf11c226144ba946118760f1c0668a810c02334408f812301de03c40798033037205a40458cb90a8e054c7528673116e256c50d842e811753dc44a86e107d233549f789c91841021e2f785d50c12261c84c8db110a20eac01f886505562572038c03509aa078424c8087014e07c4038899503c2029c742898711e2022ca328b72811707840538b730bce21542478601032e323c61d83c70296433c06090bb295e5172038c08d16e61754742898711e2426409e8cd1130a42444c885ed191e2a0466b8cb918760eac73a94f510ca219c27585d9018200e4061814f02a61e0c3cb87890dc21b8c3409211115e123463e8705115222dc101808b01e605d4214807083e3078405385d503e21ee4a7b86e1132a3a144c3898b11e2246c45f82cb074e0984a3281a11792053c13d81d907d20bfa165d4f70dc21ee48678dbb1b3e22543ad8dbf0d32134c6d241f183c2029c2ea808d1d0a26144c3898b212223c484c895f027a33445b98cd718760eac73a94f510ca219c060814f0f061b8426994e32422327c1fe88d50e0904f666b946501362f8a053c0a7031a0b2c04640a7814e1ee4867899505e217b409e40a7811a15e42698c9e810f17541df8087014e07c41658db129861ca417987cb186a281466642f3843e36ba0f8c3bf0bde175404681f11b62530c30487290f961f644c38ccf199a062c63b40a7810e0efc2ea80a70f72433c4ca82f11b62530c39487cb1b3a22546db42f18af20bca053c501077e17bc42885d5011a0bc46d894c30c121cac39687290f961f443ec89872132029c1d5803f10ca0aac3cf40a79b72391c70387b3014d0bc604685d50af20fd42698c98859740dc44a849e83e315cc2924087877e17bc2ea8087132a04f46d894c328c61ca43e58bdf112a2f1a09ec4d328c22d8a043c3bf0bde175404680871b6204f4a31872917c1021e04384d316c507860cb896d00160b2c1788c3b0bce07c45b989ad03c21b84aee42f1801617541df82f1063236c43948c348633021444a8c2885e30efc2f785d50632021c203889516c10b2e00582cb18760b2c66b8cd124622dca165c00b0baa17bc16582f1065229242f58c3486530fd46d442f1877e17bc2ea82f10633518c6d8872916d90bc604384d31a450b2e2ea83f5199d0afe2bd8c8d1132334a0c6c573197104f61df885104c20e9c2ea8e851b62530c01f8985130e264439587d90dea24c447882ab031a04f40d04217811a17b4b0f807e83e32dcc07fc64928c901fea318b70806b00d461e803505e2004c1d88c5b0656317a01ac907006a03fc26b819700260a346248c451d0a26144c389891322424447888bd11860fdc03f908b07f2314c0a78c3f07aa0b1c10b81f1295a314498a82fd03ce222419e8783181250cc626428d8af6312207fc03505e2313c009839d188a31242f680ff18a657cc6269651110e314207fcc490bda0e742ea83b501fe31341f796512c2e308c628802d014103fe62485d5051a03fc7428611130e0284449818b18a10a363d9828d11263142146c5ed04960fcc6119091014e07467918c3e81ff311c2b98c48806b241c01a8319057e0ec41ce84d706620ca416380ff051a07c43ae83df029e24f498a82fd117a0742146c013073a0ec41ef82cb127617b44788267994645bc61840ff832e4bf40098805206e0a340f8826701fd0ca60098335065217b463995c707f10cd600985d5100a0ec42b8857b206e328c63983f90eba2b3449d814f06f50cc640283d711450ca61d882ca863357cc15fc80507ae1374450428d802620142bd95c90dfa328a086d3f30bde15eca344035920e00d408683b1110e135c00985d5051a32fa086d5f309ae1754086801307620afc7f480911282328c4b584ae857f004c1d88319197904360098cc1073a0ca2047c17d050100d6483808f07ae043426e82bf006a0c9215fc5e70e260afa192c3b106490cae2e8828d8bda2b3201ac4dd021a17bc1ce871d199a17bc1ce871d0baa281401687ad002631dc65e8f23051a27c460d88f100690ca62f68696821b043426b8cad0dfa30ea086c4dd0bde0e7438e84d702190c9e61b86fd1951023e04783b105e20c960098cc3063317b418bc39d0baa452a189c267092502663d984f702b6280493a408f8bde0264483839d0e3a023c17884dd002617bc6538ccd197a0fcc8488f2318ee029c0c587b3130e3f1c65942f189ae241a047c5ef073a1c740474099920e137426b85d5073a) (q (ReplayFast.packedGroup 6 0x3302100ccbd112a06fc2ea888b198603940f7c4e110a505be6de816f28d6366208ccdc11b7e04646d641ed99ae32e49e48cd483cf0ac40d041e1800606fa0e8c4d3049d06ce00181b282472fac6018bf9024630120d9c09f037d062e1308933013502161d585f128b657ac30490f90109059e1d5816682df36ac2c08dbc817f1bc41d480be82d717541de85f12bd6516c304806501ee261c84c89810a1905764a788ee81d7062c1be40d5873e174c2b987c0816317c42e9803f0c1226144c3849d11e209d473a40af81aa0e52050c5d31176026a042c06505c6068200ec6e1058e17fc00e87c910361e0c17c826303de04ca01acc3d005a0214001889917da00d40098c45189217c41b18f63130a42549218c3f07860b1c851888f18a500d644a8bed06c6223c62984d718a2174c2f880350016448430580a1130a0f0c17a4085800606fc0428c4f0baa02bc62980f9021a31242718012815f00b444880858006313c0df808518a603e42ea810d013e3122042c003005a2fb42f88085188a02bc7b14085810a134c13740858baa000c5f685f1189e00b43048987010a30fc16383551e56222c62840858baa000c5f685f10c12261c84c88f1145a0ee4af5945b02d605bc44580eb18a100d66268c232c823142016c1c1000700d4016800303763102001c02d187a0214058802d02ba000c44a8c5116b6314c62685d30bde48c43058c23130a261c10f9091031607420aec02d01620214447800382ba000c0098c4518922d6c6298c4f0ba217b42bd8605130a261c84888f1046e4fca001c15d032e2d6c6298c4f0bde1754a30860b184626144c3800b043e4244478810d277e0dc461f81a1034618041638355029e0304795931518a2000c0a5415d989e05740098c4518920a342e885ed0c0a02be4c39099111602ba0aecc4d189e2d6c4458c5106a648c46238c230016087c14685ed27ae1034aff89870dc21e0c4788a91061e53d2058d5f3016206ec04240b1805a021461e80b1188a2d6c6298471112e3142058c89718a2225c0ae808d0bda22642e98c4f18a60a34058870b1d0a51ac4c38c3f06aa423a0aec8971132065c6288c4f18a60eac2f7896d0d96311a091c3a9024502c65ad9463184502160168035188100b604281bb005a00d462b40a78baa0f8a042c02d16ba029c0168035010a087c2f68c570baa2244631860b130e23c484c80b118ca057462d95411116319a0aec88b18ce4f24a7a8e751e8642a462e814f0182044e3708783061902c60168035010a223c62b40a7805a021401a8c571122222c0534085805a00d4042815d043e02c463483bf022605d62ea83f4822705d46f740b1843e044c05841758baa04320aec02d18d22d742f7813da8c23092089c89718ad03c62e9810c816331946348c67000b15ec3e58004810b00b404285d5022501d612d80750051029e5ae808998c630949188c66810b00d4016889918ad013e4c38fc6805b00b401a804f07aa06ec2ea8085191657cc16d8c8902d20224614809f190a17b40ba9511130a261c4c5897512ce426445f84d7190218a464680a70a923a942d58c8329ee1b849f784a1181e030405840a78f921f3c96c8c6b0e3e1d040f380a6811306ecaf980891911029e8668c0e810b06ecaf98c89110e32341d5809f190a17b4b288084813f135c00940898486021626b8c80809f021401681c7009e57cc5b685d5043e17b4005888f25e62dbc304898711e24264044888b16e102263018857032e4f2473a86291e862d9c0608b650dc244c412094b6809f021410f81c7001600b41ea8197009e222c44782c706aa4bf413b824d029e1e0c02c815d0a5606cc27240598bda40dc2ea8609130e25bc7958cd3218632da027c21f0bda002caf9931f111e013c02c80890af6222c6678c7b0baa32ac30583b70f9e03344c2898713165174471892912ea073c47888bf01de03c469a91170d2634941b9803302d2152418e84ef09da080a044c88b19a501662f6860307aa215c0cb848f111617546698c7b0af654443e7898512ea027c898824109d215240b48d2509ca03bc07081ed02ba1a9c0448058813f25d43e78603111632dc75281691a4a03bc09e80a7183d013eaf9888f043e17b442e85d3009e182c4c3898911e2426445e95431cea53d48548f43194e32a463780c1029e1e0c370857b0f9e484404f834727fd013e10f85ed0c06215c0cb804f226209040ecc5d3081a182c37089870c7652da027c88f10ba174c10f85ed0016166c81b8609130e23c484c8e7529ea42a47a1808b0182053c3c186e12422013c1009034814f0d840534085805a57cc0e3888b07d202145b68b7116b2026c42783ab04c2279c4f489eb123a23043ff94f503b2053c98a82f716be0aec1db8934810b071c016888b2be6223c0428c3919a6333c1219465195623c44c3860d0b0a134c64e4085875607c40428013011a17b42bd81e12c820816b288c2c810b180c42b81970ba607c4042896d226209040469511130e23c484c8296810b07c407f80850b02081214ec1eb2bf90a5e73a8f430182254a07fc29701fe30e214bc1f106a609ee6178205a46232ca0f8cccd246230da0aac155194d0786a318c3482eb15ec645413d925224841a38391052e0a72091c5ef0d95047e04d8b58814f078c102838b1d1e0e3425982888117) (ReplayFast.packedGroup 6 0x7429d82d5000a046445188a110ea0f440cb8d25028a20ec4e183970266050c1ab815921be0bf40c89517055a02049b3825724f653da0acc357026607ac11f8719056621bc963874903a616c413c41438582196a08cc2d5000a045c04582d5000a03fc1b0801d0a76046469281450ac206f415b411991360d840dd83d11e2e04ac441803b0ffa046407682fb213a047c27387a7028503fe16a8005022e0b5400280ff1a4a051e2b0910f056d05161c582c7050d03fe45083e91136228416a8005000203fc15c838b058e2ad207fc2d5000a06ec07f41338f6e1e9c02081d319e5022e16a80050116538445040e383d2369ca74408b85aa001478b81b103760b540028f1701160d8416a8005003a14ec1e8812b0076038ca708119853a0f440cb889b0ffa21543dc839705f646340ad88d30476064408c82130d6e4d9a095c361058e52d41078ea1056609ac978894c81c7007429d82d5000a022c1b0800107a2220c3d780ed01c600eca7082fb24160bdca63889a823f0f440cb89c300820bea08cc2130d62096a045c3e902320b5400283d10002022c692889b057253dc1c2829e81170b5400280010232065c04582c70572226c97e82a92c024b62045c01d0a760b5400280010232039c0c8808100020f44157838b0572022a078c00107a203c208cc3e905aa001407fcf17003a0b5400280010a7640dc2cd83d101e20b1c16291c31a2206248708a892a0a2d5a078c8831a2200ee1c58146803b00ec00e81bb132900ee185803a818b23c42ea94651e5605bc08c409f9cea4bb45cd403b803a06ec01d8013132900ee01d89948127074c96c403b8076065c4b6821f03a218344c3909901fe2dc40f893c916cd022ea70889a80770b5400285fd07a2065c01d8d170bce2154247912d2722172c3a5874509f2291c386802480770b5408b8004803b0b5400281c7003a00ec0098ca3000e321466185d1076a2abc38f81f3284a30c201dc4d50039001e082860305161be439e80071a4a0e2c15989b70d1202040af82fd15960bea016c1251fb5007645182d5000a071c082801d005a328c2ea8c85197a09fc618801703e60a0c639871f0a42330a016c4d7038d007604f81c6800b00b40028899000600d40d9802d000a223c1b185ed037e046c44a803b07860b1c2ea808b0a0200741de805980b212ba045c5d50a76022c04980c501d63342062c0eb150206340b54093999e335cb0f80e4811717b45ff8c03180a2fe452494f2807717b42ea801d05a60bcc2bc83ab0046138410183f32ca242549218c768047327ca968c6c803b2ffc601812b1809001601681b30bda00d4001808b07860b1c1aa801d0046225c00283bd007614041658059930a261c84a90a311e206b49428a8119ae05c40b6815880770afc4c28987214642640f640059802300c0028c048047226c1aa82c70a76008c3dc94f70d020be432c84ff00760a3438c80c50c561fe201dc355058e0f0c04940238a760f0c1aa805905d60ef42f6903700462614742402390aa0d5416383c30a7642540d681690cea1dec344927d0ff21a0417c8d750c560ab40ca8161262600ec0114059858e0bac02c898505e1016684a90a3291e2dca00ec02d1122022c01681b30bda00d4001888b01e2047c2ea8133003a011ea888f631951007602c83bd06aa0b1c2f68985130e262c4c49095117e22f40d681690cea0a047958355199e334c655857b048630e40238c1f0d3600749f74047842a011a099c035036600b404580031116135c0784059877a0d5416383c30a7640dc2ea95eb02d219d43bd942f029e0ab402c93130f060be46ba888110fe07f44ff81eb028a04cc36e849509ae17a44e8411f89ae0b8a078c355058e17b41658985130e425408f83bd01e2523c0d6928504e627f45b68b7102e214b208fcf2b180503c64c28987212a4264a478b6d023e2dc2045c02d036600d400181e105ea03c41de82d30ba6022c28082db2a5a05cc1518cd481e330045f88c03180a0edc07842f5912e0bd20f7c1ef17f10bd617585d505e615ec63c952d19a90bce1de85ed0c1257ac4c28173212231dca798c7c85e317b42ea860a85d72ffc6008c050af6562ca7941e1805a22440f0802d036600d4001888b09ae175417183bd0116140413b82da85c717b45ff8c03046e2fda16dca3918f231ec2bd85d30109022e29d9037057e1754af5898702e642640458c7a83e3334c0f88b6e859717b49eb860b0ba6334a15fcfc70bda14ec81b86090ba632da15dc8570bfe4a32146c4d7037d09de0b982ea8353224c0d4426f98d654b464741a9991609bc64188890352323c64082758ba20432137c5cf021a222464742638d860972126cc8918525904646420398de54b465641ef98e254b465c41b38366000c01a802d03de2244689889717f622641de8203194632fc66183f3212a42440d68f3f280205a43e4877b18e5080665182011861080e271808c8403092c66041ef806a000c01681b303de2fec2f88203040232f466082378dde1032101c201197a25f44458cc28403087c26b8ca283df00d40d981ef133632f20f7c003006a00b40d98bfb19460804618820303de0d8c65e85d519820e9c13083bd109e26044ef89e713d224c448e88c105761ffc5a381a08407080c65e41ef83de0232101c5d50be218244c390990136))) (q (ReplayFast.packedGroup 6 0x50c1cb40998f660f44a7b827d02f200ea049c4d70117022c04980130baa186c04685ed0c16261c47880e900f6055416782df1f91024e045802105aa0014000848f032e25b43008f17022e178c3d983d1038e0d8c04c80931c02064401d84d309a2371c17d82f900123714059409985920262049c3d1032e0b1c8e1868105f235d4153408b800222540e340878026328c65e8c85005b09fc6184021805a1374010407d8baa004c3048fc72c3e32841258c2e80eb182c4c290910aea01260248c3a80b7182c4c28987212223c4039809f02bd00a6009820080430b54002802d00020f440cb802104ca05ec0f99341156a07543d8809c80430b54002802d020a00a4009800107a2065c01081b7055e1a1478b86010e8a020402d8365000e220c0c880ed023e0524a6485e903aa2164543405b9e2e0f441578ab5272e0b1c0eb807c808330b44c08caa80430b54002802d020a00a4009800107a2065c1c583931e2e00841b280070bae220c07694c929d20bec02087a305dd008601682d5000a3c5c1c580290026000402d807d06b2220c03a80ed0c3253649cb9393268e0b5400283331e2e000419e8105028e17540dd8847026e1c7c26d84bf0116008202dc2d5000a00b40828f17028e06ec00087ad113d012665688c519ad00b600096190002024c1b2802900260b5400283d1032e045c78b802d04ca05ec0f190c50f5e00ec7d7402d85aa001400080290026024c1b281171e2e0f440168d0d056a0abc7508211007606440a094c90dce075404688590bda01240e3402d85aa001400080290026024c1b28117005a3c5c1c5826b0442016c17d88d30282007c27382112ad9016e014801300021eb418182d5000a09b400087830f5a075c2ea860b130a261c8489099010e00a4009808d0baa01cc98c8216809300a40098001032e2254115899500f6016c1678048813f17b4305899111862614848806d1dea4fdc63e40938126586400040938002024c1b181c681270b5400281170052004c00082d5000a024c0cb8f17013e05ec11080e909f9027e78b80f1038d024e014801300020b54002802d87a2065c78b888302f60b1c6ba87ad005a52a40eb402989aa00a2020c7a30081022ea288aaf027d021e3d887a31046024a03ecd751a2100a626b802880eb220c07681f905f900865c18c7f0042327a014c00105aa00140148359058e065c1e881c71386075c3408d75291901ce6138f23187501b60438c8e805300a400082d5000a071c2c58363112a016c306898700da045c29d83d100763c5a036c06d1e562dc2036c8f128ca3cac61c405b8a7615ccb0f827b16cd0126306809f130d00a616a8005022e00042698029105620b441182d5000a26540e3889506c6087c1e88d17030a05fc02d804929f61d52024c2d5000a0f4400081eb00da1f72014c2d5000a045c00082d5000a26540e3889506c64d6410f83d11a2e06140bf804900b600a442586af0d7201f2014c89506c620dc0168029042652a4039405b844a028c02d838b04da00b4870807300ea0de409882f680eb514c17481f48093265416a800507a2345c0bf81850002071c1b188391086016c03a8213011602a402494f88117265416a800507a200040e3836326b248ec03ec02500db0494a54405b844a028c021c38b1ae9010688e8258803b466c0638cd4800f038c08c400180020b1c16a80050082041400380e306ae3c9a003c2d5000a000402081bb0116007429d8007113a0414021805b063e48ca02dc19707a20b1c4e18105037216e42d7806d06420acc39c805a80db0cec10e82790301010e16a8005000201040dd808b003a14ec003889d020a005c163816b0bda0ae42cd90370baa18244c388f102c1010600082c7003a14ec0cb82d5000a071c1f48041036201f48de91870ef501060e383e900020b1c00e853b05aa0014020812b1e4d010600082c705aa00140e383e92386022c08081890175000600080410116007429d82d5000a01b40e38105000e06d444e87fd29ee57ec021406d80020104045801d0a760b5400283d1037622441f487fd2bf6045c0da816d02de0abc15a82110ebe02b40f5923b025a4ccc054400185aa001408b80410116007429d82d5000a00040e380070f510006020808b02d6007429d82d5000a06ec448889707d21ff400095fb01ce05b40ac806d1e2d03160cc8ca881470a3c112406d91064be40c880811f1d010603680c5003a14ec04582d5000a071c003889d02e6028c78b8105036a0f440cb803b01da270c02082fd047e48ca0b9c08b05aa001400e853b020a06d40518f17023f0f4401d80ed023d028e00e853b05aa028c002406d818a007429d90370b36022c0b585ed05aa00141e881970baa071c3048105130e23c40b9826523f207cc15793410e6a01b20b9c36d02c3057c3b681371511031616a8005022e00740458897057e261c16a800507d2000444881bb0bda14ec1e880a31e2e426416a8005007603b417d8783018a05820b7c38b053a08ea0b6c761278a0acc1c5826d0cfe2ef4012416b89aa022a0b0d0a916e1057e609916f180d05663138b5682670e9c2ea81a082330d5cab440e3841e3a840c1835702fa09ac071801e81ff334c66696511951027e07f88f10baa027a07fc98711e2261484885d528ae39d46cc8f231b81022e07f808b1396) (q (ReplayFast.packedGroup 6 0x239205dc5d50019001616a80048167036c18940b1832e2772057c1970f2902b642a814a814711cc45840a1a8be550a04fc60b130e024e4789099012502669e7812881270a5c00740658136024c03240298bda00a2049c05313bd00662f885d10031023e32a87be81170f04a2d85411419021e2f6857b0e6502162bc898b12be26144ba8545289e116a030c48f00c10206446928a80ff16fc7e3407d9a2a1a6424d845b0a86109c3c3881a80cb17c42ea860901ca261484a9515130e23c42ea83a702664bb4068813b0047425442883c102ee008a02cc8ef00a7425484887432a2901260818548808711f430540298af20282013d55111e2261c2c085a50b31009694a8fe5090d008ea8a837722510006043800105aa034c0024001804a57cc000401580264fe2000c02500fe010c4498001195a0b9c66b4001804a01fc00a80431126008c0148001004e0d6416382d5000a0f2c2ea80131a2614041e08058804f2fdc601824b17d5008e01280431126226403f8013000201242b880270af2014c16c809d0126008c0328c3b18fa07fca11406588de0092029c08f180a54745f8402780262fec6518cc31982009c642404980fe010c2ea80130002344c0458609180a330c3ce8c7c808701fc00980011a26010cae4804900a615ec65488c519a5014e03f80290093009444b8086808701fc00980011a26005428082d500ca010c2ea8609130a261c84888f12132023c02480c50052553c029406580fe00040404015804a57cc03f80250026000400a889900ca30146478cc3197203544498cd6804f30c40138c7280cb0004012807f0026175400a808b00ca0b540028899093e344c04283cb058e0d6444990a30052261403e40858026019404e8085186202bc639408b80fe004c0008d130c12261c478898521220b54002807500b60f04af58f3f02d21f240b2809d22de01ca00ac07f002640dc16a8005052600040128751002a010e03f80130002344c01285d50c12261c478807500b6225c02183b3018a04340e48cac810b15cc0f7406597f215cc5fd40538baa335c6478a8107660212024c5d506aa0b1c16a80050be218244c289872b563cac66b40158baa0124689860900ca261c42883c1213236c4b0a866d002a014c1d4803f10ca0aac37486410e6101fe26a802480cb335466b8c3b116632e2024c1231801010e0008bf3190a06a41e08c8e804b000404c8065004a012402182d1194d010e000809900ca0094024808b0bda1754021824d07660e7caef82048093022c2f685d5180630e4646839b0766452a021cbf71806037c5f54025813201940128ca7186a092c66740258002019404c8025111e004c689807f0086012203fcbf707de2faa032c001038202640128001111e01945ff8c35199e33441d480eb18ee54b40588cbd0ae201fc16b814f02ba53d203fc4d32c4901960008025111e02640328d1300fe010c0568c3a8087009402183ab013e30c4a9680eb184d027e16a8005078a026c37889df213200fc84a909106fa545479f85411afa31ca021c2d5000a0004012888f06c602646608c3905a60b1c493837d008623c4099814f105d01fe6898c032c822faa032c0990002009444785d5014617c403f8c3b1872289c1e083ab013e0ac40a784d303460b5c6158039185e059c2bf8153142e103489f95ff2a2a02d437586d10e4a1e24032878c80ff000405185f100fe02b6b208cd680ff17c4b2085d50be201fc2b884d3193a15fc51e8cb680ff17c426b807e8147300c5f5818f1809027e2e983ab03cd0276009820319450266000819f0049024e1378c84810f00040e040258002070404380250baa00040458047130e17b484c808f130a4244478815500820664aa7804905be425492180930c360b540028355045e0b140af869b20c9024e6378c27284631ea047c0bd17ed022e0098bfb194632f4618810f1981011e2f68046810f00040e082d5000a0f1401280130002021c16383551116344c00385d50116182481b810929ee0ae4092829d0e31022e0098d13130a261c478805b2b5632b41f78c3a810317540098d1301021822043c025002600044458d1301023d8c651820317ed02064c28987212a4244478805b00ea007410192431e7e0b9203ac01304cd016e5fb916f17d5010e16380d6804b135c0034021970e25b2003c1bf0003000400382d5000a00841e8819704ca4d040bd8025020a07cc1fd80dd01b2010c13283d1055e1ecc02d93e70422110202dc19702f654d2021c365156900962c581c6800f0004012836506b2001c449808b00b50096000800705aa001444c887505aa001478b8025058e0b5400291c30002001c010808f0f660f44021801f04d63412021c12d00860abc15a832f0125009616a80051e2e0b540028007013206d400086bf0042022c44980290bda1754009888d07a200ec04382af056a020438f87350322056ca6480252ab61f2403a40998116001c000889300b700a42f685d51132223402d4093abf602b2045c4d5000d021e3d9816f05f6556c46989b704b5001e04982d5000a00040458013020a001c0a28d250ac20adc4db882e800f024c000808b0376021c2f6800706b20d942ea805a800f0b540028f170042022c0498013000206ec08287b307a2065c04c80070076227c42a809c8133227c42a8098813b) (ReplayFast.packedGroup 6 0x68caa8814f0182016c36a840d10ca03fc0898cb480b717b42ea83a30c16261c47881a301821acc4c588bf19a600b465585e3091e090426984b5193a1b8468a40598082000c023888f001600a40464057808e002c046804100062244667831b00ad011e0208891008e01646268c23246206ec5ad4059808206ec0208003008e0164301819710ae016c5ac95832a8230bc616824112da44c404685ed03b1016e0208003008e0164378818b059e397c301819710ae2d94ac1848f16ce44d4046888f005101664488c3500b206ec5b6405991224f7c3c88057911e3332023c041000630e4628804703762dc2023c2610742029ca30946501de16a42f688ef1a4a33049dd818718f5010600281be805b334c0138cb680532dc418d8b6e800f001c5ae401b8bda265a00cd4572aa236b200ac1970bc6006c38184f30b261f9411c8612800b135c00980150be2001400c80d1198200a411b8cbc8033005c02080190002316c0028cab0636223c65440198052000400280150be20064633823718c5006600b8041111e00542f88029008e00140168017281e0062016c0170082223c00a85f100520014076802d008f23a418d8ccc805b00541de85f10052001405d8047130a42540d780f7035a05c44c488bd131622fc4af898711e229e46698ccf12ae54342bd81cf122a01f426d8c9c8053005c4488040802f010400a8017000a004c66185f10026000462f80291982296c04c8899197d005e00080bb008200542f88017078a00b462d8c6904ee0f040868f6318aa31944c2835d2ab100b626e8005002a17c4016801709ba010400280150236015c6558ca700ca0a9461640578be2048400c88e905a100661f78c38802f1374000801718b631a4631897d0069005e26e8005002a17c401684dd002a001400b85f101e20054a9680050176010408d83a3003229346558ca70e5250dc05f87e313e205c4296808a803321441de85f112fa31dc1f983c306ba42548488219035e0a64a1a4017800202ec00b804700322614848805918d2011666b831b19a9005e05d8c5b195a32ac0678ca8800b01044458041112a010400284dd002a17c4009801701a2330c65e8cbf0ba20f047b1898513163bbcb0b9095212222fc61887cd08560534639820f182d005e00a80172c2202742e882770089005e00a8017025e001602084dd00ae225400240578026240a002c005002a175402b400589ba00542f885d10032011c1de8985130e262c4c49095212223c44af88bf117a06b40d7805919a233540e7857b09ba33440028c691502005407b81710ba254344ab891500fa06aa02cd52712fa333200cc5d118a61dbc62740178baa015c00c8cd5186e005c0cc4057995a1dbc65440198af654444c290912a9e006461d404598fa043463c4041802a069c0e0401780b2006200ac0130002005c0208bf717f62fbc2f6801517fe23a4601804511163012022c04117ee004c5fd85ed002a2ffc7b1898711e22614848800117de23a460180571e462fc4097805a802b01040008bef00262fec00b801518060c6c02240158082005c02b801317f604d402d88f1130e3a1444c801480af01045f6801317f617b45fb800117de005c02b8bff12fa23a40938c0480af005c448804117ee17440098bfb002e301407c810d008b226460040418376005a016c0dd195900a60098cbd01be034200bc1c10baa0004009819709ba021c1e88105002e315c6318c5b18be0e7413f85ed184a59440f98c670e3e015c5578d2518d1005e08283d1002600a464080d3191217b44748f6307de32344c28c29002e02f4848803b1a4a01b2014c013012200a465e802d01a100a6048804501ca329c61680d51956010418d83ad005227a4654833f069232444608c6f014a057a06ac0e5020a34940b485d50ac2221c3e480d51026088c63740e58bda03944748f6307de261c4c88c3911e2230c4d78c27110e30dc1a7822302bd03962ea8c3502aa092c4788ccf130e221c0234045812204142ea8045121a32b2022c5ed00263d8c4c289871322424447888c322de30ec0738073076a01141ed8c0681234de404840df91d23302048c1f30e3e17540098091155e330a048c1f30e3e17542f6809101ca2abc06eccd111d2335a048c3d1020a065c00980571e2d021e26e80dd0122021c6408c291882090c64440878122004c0438c49197a266c068408781d60e6404885d50bda037c1d88087064e0f7c49d894111e242644b581551ec6221c02040df988a0fbc61140d58002011c1198da08123175400080df07aa024464080d3188232242f6860b11d226144c38c8d125223c444395511916320c083930901aa05a41a58c6b076e42b2048c3d50baa004c1cc8107261205a40808c49197a03441d8809107be1d74660893f1282055c44388bf12d632bc65f860d01aa20344098c72820317b408085ed110e011c4c3899111e2230caa889af144230fc06a8c4682032884078cc4501db31344748c5081bf037c0758c81188225f464440eb81be03a62ea890c81bf037c62940e7986230ec3518c3681cb32b44208caa81c73124628831b189d037e1928c8e80af099400b805681bb00140018bee81b30e8c4c389431321021e1d8808681af5514857943e81ab079413840d380263212057c601015d03460098ca2818f093c2c140bd832e)))) (q (q (ReplayFast.packedGroup 6 0x17bc304898711e2255c060835d00060f2c5b884a928c632ac61c801704ca015c38886250fce087401e80aa80b7006400881c7005a1754011804d009e023400984f30b26178ca3f800f22ce0242026c003043e01a4742402d87461754001802d007217bc01f86090dc2261c478909912ae25fc0608b6f21a20126a318c368073027410f802916e63354a9f8c3a805b175400183cb004617bc3048985130e4244478895716e2334c06080cb019a30e4655821f00ae263410e872e804700a466b4021803e045c230401f84ca070c10e8a0b002f239c00f401180b617bc00b81c7112a17543048985130e4244478895701820044a3184a900ee000c10f90d11e461c4c637401780b617bc00c81c70baa0e8c304898711e2255ca8680c10072054401184a90bde518c2ea8609130a22540168c2d002e00846184017986e17bc3e58049002d00b600183cb0016099402090d10512441c026828501720292011c89516de17bc304898500060a4c0118b5500da0b3c5b2802d0bde0192036c00300160112032c7cb0093065c42a80031e2e18040b4913109d2012202dc05b038e22540328029043e3a1400e804318fa33544c490cf0682058a02dc1c700b601962ea802916e6045461d405b80060104021404f805217b45b994631875010642a8713003f007c0df40198082175400180190bde18244c388f10746255ca869551018201c4482803f246e1b848688c2e803f065c1e5826521a20e5c07080db059a042c10d801e8033010402d801911f227ac01489ed19ad010603285ef008201b40278e85130a42447918c70808301942f7804100db087c2ea8609130e23c4a869551120a518c6174041920e14ec03285ef0082013c5b38c8328c630bc001802904ca2254867946726c63a8493e835b1552511a032c64900b6006610f85d5005200645b9405b8052013c65c404180261754020808d0bda18244c388f100b6004c046807100fe2d9c2548ca080b700a4522807f00d901062ea80430bde18244c888c300820ed41cc83de808f087c03a40418086010444a85d5008617bc304898711e2011c062807b0cbe0192023c013037e000c022c0b9017901062ea85ef0c12261c4788046806b123c929402dab4e2da200dc4d3018d005e5f587bd186d00261ad95688007000c022801b09aa005c01a4003803617bc42880410c02005c001819700b606ec0168089043e002c0438035145a313424c85d50746182c4c28987212223c484c8f2312ae543461f80c9018605440ef84d318a2038c0048c43081a21941ae91310af21bac37187830f1613a414b931707fa14444638925010a10a44564089a8c2308a043c0170082000c0278c46805b01040dd802c80b7006c00b8041000603a46204045800a00b600b8b5a8037022400bc01b005a226400b4027a8c230e200dc02d008a046c00b801b0bde0104001819700b6026444a85d5011a0fd45358ccf0952182c4c3936d004d016e2ea83f51966560c44a8cce805b011408d801700360efc0208003032e016c01680990952021c44b808c810f175408684d5195100b608d8087043e225c016879b2b064f7c61740878baa04340278cb480b7011400d83bf0082000c0cb805b0baa12a41fa8ca7199a25b40868cbc80b705d402d4071aaa232da02dc05b1999011600b801b008206ec2ea807107ea0112038c3bf0026021c5b488990125005e7f38016804f0e941df8985130e424484c887d10f62194433872d0e561f443cc88d0802f006c01383bf0bde00a400b831716c1009e01384d7003617bc020800307321c74022c4d516d9009e26b8b608037010400181970052009c0539583197202840148027014e006c0228c8f113217b40148027014e006c0388b73008a201464780410006560c65c83a50ba6065c668866f0c161b844c3898b11e24264a75895f1cea53d443280c1029e1e0c91a94e30012327c1fe8415082e15e446a91032096028e30080a280e300a40388040808b00a402080032b0632e442e8197008a02864b68cc28037029c01480410006009cac18cb90bc6174c1d880d701b23354050801b0c1502860208003074a0b5401484f3040e164c49d947f13de0f72036c029002e2174009808d0bda174c71480a11469009e01480a719ae1754013806d191e0ec40568c3b11be00145b9406d804e00a40538cd710aa01040cb806d187602fc0149461128a006a036c0410376029c0148cd7112a33542ea80410006065c10f800b2a22261c300806c804f00a466b8041000632e4013815719aa225409c8c8e817f06ec5b940ad8052433c26a92ba814f01040218002809f013caa840438baa00a400b8013195a2dcc00d8042814b2fdc2548bee813b00a4022409992da004a049cb6f04ea2d9201ac03509523112048c0291809022e0148b72811300a4629408780522dcc5b6897d16c901f64c3840b0125013e478804e80db23c44ab80c1015901960138c2e80b7009c6594047808e1acc6404047946e2f12014c005038e0014023888b0052224402d80010111016e0008b5d0053222c4478029008f06fc9bc8046805306fc0238029011a538400940298bda00a202cd095058500a6014946118720c6c61b405784ca4344a4c8a6c808f222c02081bb008e002c020889100ae016444785d5011a17b400183a30c16261c47890992a1a) (q (ReplayFast.packedGroup 6 0x3e1c01a9013047a402c423801280cf135c005402f805e00d403382570a52003a033c035202600bc7c380ad201a0294807885f1dae43042a884a5000d00be044900b005e400c12288a4805f00bc044900b026e006c961402f806a404c017900f013a40340258085013e00d4809802f201e0274806847b203219ac044900b00d648bc489896500ce201c911409f84522292035c08920160c44033d01b106a1672017c035202619ac0e58339097e406c80b84c11faa0a6c033802f00d60834114830106220e1c7fa402f80f249bc7e184c11faa02d4487891111b203f407d81a7023626ac93c802f07c23fb43c2813b1fe9022619e80352026217c76b8007018e403404e900f00f2027c45a84d7001649e400280891fd9031e19e803500964d5c04fc50b04aa003a042d6331fe900d601a8f87090a217c76b8007108651144394035810a403c23f809f201a00d441e9298806b00d480c8085201e11fc04f900d000e48b47f6885f1dae0b7480588490b3e25142ce407f80fe4a5c80540c5897e405a042c8430eda13047ea91e51fea11b43668229018a135c005848f097e405c063808504924b2c03c900b200614ec93c8208818f217c76b8f87023a3f0c256854b2566430412940c580b6139a04bc0990022404c04b900c818701c401140bf8e52006204ac445012901162228044817b111420140bb888a459201fc445007d02de222843081631114216401188aa0042056c457002102ae2298010814f15f400840a588a20042051c44f002102862268010813f112c008409d8892004204dc4470021026622c801080770e0c01d408d89060232035c06700d500ee352803a812f19440e6409380362132042c483010902460379394811b094429b408b806e18f422b939f01290226011815700790086044804d009e046c0cb80490042001a044c11b07d9021ea7589f080d300740e3800b00d200643e681bf100a0d0400d87fd07d2414a042c2510d9901fe011800f069a004a03bc0130046005c170804c80d719c4956406189aa001a00dc007003600d40cb958312da00f201ac07b0045006e003801b00ee005424783c700f6065c42a85e7112a433c38980b700c2197426982910b3e038406d806b016224da00dc04d000e00540cb88550bce00d4274807b00fa25b4011803d0bb63c7c0ab88f312e201dc44a80130036143a03ec05b001501ee02d807080ef016c0e340758932001a039d231002d01c6002800a80db17cc68c4069800a008a032d1bb11d64dca000c00104d1016e00082a080af00040fd40538002475a027c00117f901360008c3280930004625404780021622022c0010b19010e0008b2c807f00042c7403d800232c201cc0011b9500b60008e368053000471c40278002321a011c00118c1007e0008cba803b000463a40198002332a00bc001198900560008cc88027000466340118002325a007c001183100360008d54801700045b5400780020032002c0010339000e22280968003000400280110bde000c0078006800700440138002800f04f400340038baa00442f7800f0006319c00394610ec6309462b800b1dde01145f74011805231a4007c0050026135400a8011001e008c009801f0032005c046821f0baa17bc00e85e3040e365a00ed58304f5005e26a85790bde15c4013801d002e30ac9188c98802f178c2ea8016804f17542f78039000500660088015001e008c009801f2b0617bc00c821f011a009c001866116cd009e5ac964116d900662ea85710a762d8c00c8b66803f17bc5b8801f043e009a00fcb710a7615e4b0f8c9d0baa17bc00194610ec630e4646860b1dde26144c38c03212223c40cb8f232a1a31ec0a7801f06ba48d423088230079004e0118015002612a401680bb0bde000c03d803980d2182a009c01500460044009808d005a17bc0018b6504960fcc4748b5900a62db4a778b54805b32ac2548b708047005400880430046022c016821f09aa00a461d923119a100b62ea8571005217b42bc818d193e00662f180178816027a007c015002215c42ea80170bde00640168039011a07442f184f319a6003c6cb40398baa15c429d903710a6334c2f1807d059500b600b80190bde15ec2c2821f005a134c3c8960527be30aa016c02716e10066009808d25e615ec2548ca8802b001400a8895003100762b98c2f28c22d9a00cc0110032175400b85ef003a087c01f81d10bde087c02381bf032e026200ec0290af60074b118c78803321540088571003217bc016821f007e179c02381d1070a00e2023cb6928c2572201fc01301e62da201cc4f3037e065c0c385fd0b96481424887f70e9d00b600c85ef002a0044001853b0af64bcc25494611952010461b40198022005e0148d5909a6010a00ac005038d004600280190022005c00a85ef0baa18244c28987212223c484c802d009a25fc01c808d008e178c103804916dd00e60148f2300e651945af402d8bde1754304898521222dc463d94631e46087c61c4015803200442ea802300720134027808d002613cc2c985e3001e261c30485f1002a024200bc0110032071c2ea83a3005a0d7402d85ef0c12261c478909912ae5434060814f002e013401f94eb103242a416786e1104a1e0c02b9463185a538c85b8415082e408476d80a3037d015e84c8b59013622645b640178baa) (ReplayFast.packedGroup 6 0x560c01e85e102d200bc016801c8063001c0cb8601002a008cac1803d044e178c00c80050482009c15d402f857a53cc043919e805b001c0cb8601044e178c2478221082e038425a86e10e221c0410580bf213500ae02d81be80530ef4130948f03ba23f2006c0170016003402685f329e634644f8825f21324f447a1400d81960032013c0230026007c00a90cb13ca25c43b4803d13d223043c88007022239d40a780c109a652dc2ce808f0a690096a94905d000a23f486a8012800b001400c804f00520134013804900b6002c443801507520092013c05b111e221c049801f009e009c038802310c2020400e402980320014418940f000e135c0248887002a013c005807100460e94012c093003e17d437d888f004d001600c8857000e065c3018025110e4de402d80150092002c44780271fd2001449d802311e242648a6803d04820a5c8984025809a223402d800b110e00460398014801b09844a84003801e008c003804d03ee076c017901100523e1c0018805001a026405180112026403c806867d0eda064a006c4d3000d000e0148f87004a402c0019013047a0974007400380523e1c01790110056406c02b900f08d200bc80880291f0e000c7fa802b2036015c807802520160c24008900d214e13047e18fd5023a00b48018253066e08c4006402da99a43049028067220900ae012900b00523e1c0179011005608a41189003005a028c008900f201a581c920402d80523e1c012900b005608c480182290cf600bc808885f1dae20ac018846324ee39ec806832d006e01ac80c864f0eea08ec01693a6805700ac0074031805e40440148f8700063fd402f900f0a7e0212015c029004a094c003802b04c6004a015c0291f0e00bc808885f1dae028c008900f201a1294251855b218100960148f8700063fd402f802f20220094807802b1fda00cc09d803101320044809900d214e13043288fc31faa02d408e803525ba08a412382350396400a01ac0291f0e00bc80880310132404c008900d214e3f0c012900f09823f5408e802b1fda000c7fa901b25ca00d4114824700ca0c448014035805e00a47c390110062026429b901280630094807846900563fb4012900f005e4044809805308be4032015c025201e00a47c380031fea00bc80880312026026422f900d006e18f401592e5008a25ec87f8075017500ae0189013005e40440148f8700063fd4012900f0132117c8068051200601ac80c805f006a476c5d9853b0056233201ac229011100c6012900f005e40440148f8710be3b5c0188011012e403432880550946108425e85188063009404a402d8a0200b2012c0291f0e000c7fa805f005e4044051853f00ae011480d897922c202dc33490131066004a001c0291f0e0094807802f2022000c80980570062406a012c02f202200a47c38025201a00440018469202500b601f897b21fe01d405e40258006404c0148f87005e404442f8ed70ca2009401680a3201e133426080831f863f5425e913b0a76157459b805d220a233428090f3008d00c64158012805b000c03f4025800e08a4001901300523e1c0179011004a028c80784d5228500961148003202600a47c38463201e00948018231201600b480d8833064601ec1b5402d80523e1c017805720210096001901308c6403c0148f87005e40448878034800700a47c3802f20221a3c00182290a5208f4887900b20364a5402b900e800700940038031134e00b40014031804a00c40148f87005e404404c80072a0618e42539014806300a47c3802f20220264334845f201d00b60148f87005e404404c840b006600c40168fec8007233c01280291f0e00bc80880990006117c031900e804b001c24c80291f0e00bc8088099201a00e401280370c7a24b487180ba804b00a47c3802f2022026434782290a5208f4012900a80731a3c014802f1f0e404404c84870cca0312016d2271f8500ae87980448053001c269802f202200a480780a12026026c80690d909aa00bc8088029201e0284809802b011a402a015c02f202200a480780a12026026c806865105da406c86c804b1212400c33b806f060e00b4917820d045200ac90087371fa900b601790110052403c05090130136403432882ed203614f486c804b1212400c33b8090805312fc80b8079005e404442f8ed7013a110c260853b00363f5404f90130ada403405284d509ae251400b800b26f6023480c900b0a0a191c40b8043005a2fe4415809301ea406c01480390cda1dc439082b310c61a844b292a8814b04dc04f90130eda139a04fc079097e405c0179011015640340258409202a1d4c00b84dd0151027625f901700f200bc80886190cfa404c055900d0096102420f90150ea6005c27180a8812b11a4807408b89a6029a044d0fd0a510216022897922c202c203fc475202501ae282912b21d600fa01ac057203500be01784811f0e119c8078473201a00d48098085011200bc2408f87006a404c239900d08ce403c035800502361914280808b12b2269cb2788050b3601fc00d87550389022e0178473201a12047c380352026119c2cb900e811300d4809802f09023e1c239900d08ce403c031806b006e19a404a808b1196232440290ff22c2191405b85010a76166a042c669226d01ae0178035202601ac34d801709be001a035c02f0902))) (q (ReplayFast.packedGroup 4 0x40098003003e001c0cb83c70c02066c01e822709aa00b40dc89cb226202bc1828417004d000600f800500120074000952d009d0006002801f0012007479189f3125627c484c88f113f221c40008003112a00540dd8f4321521b841d585e10776214400380710346068401180c105ba0af486884d5062a24d402482950019002644a8015000a007c44c83c3002e00b4004804f00b6180478b81b9009203bc2f083ab29e627c4369800c8013069c0154003800e135c0308011005e002c026801f002e00b400183c70c0206e478b807301de012400a8261111601b400c4003800e178c005804f00e2008c00b8013000e123c34f801d001e005444580192a1254a407780490012000a007c01300461a7c00e85f5009a005c42e86f100ee205444d8029001e277c02c804880230044026402f809a00f4005801f0196004400981a5018500460058899112a0042016c169002e001c00f848f005a21542f3805b1116002c5c38019112a17cc00987cb005e0124a9494f3009e27cc30089770b9613a40458548805f2254009805b170e01ec01180071116215400f81bf155201a40cd86010076565401e8a09070a089c11d402d803e005c00380150056065c02d800b036201c40398023075601340598031005a012413291a501721d2c1168a08805b) (q (ReplayFast.packedGroup 1 0x1354000801300e2008c00f8005009e1a7c00e85f50006005c038800b04e6001c004888b00820064a9480488013005c0118015004a0082002c0710046) (ReplayFast.packedGroup 0 0xfa3f9c08d8001003606fa000c05b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39123 : (runProg 6 (evenMask 217) (s39123,get4 s39123 0) p39123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h64 h76 h78 h80 h88 h94 h103 h104 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39123 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3050,(R (R Z7339 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z941,(R (R Z3975 u12 12) u76 76),Z941,Z941⟩,⟨Z1733,(R (R Z4934 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5698 u112 112),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z128 65),(R u128 Z3243 128),Z7748,(R u65 Z128 65)⟩,⟨(R Z1121 u24 24),(R (R Z4117 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u104 Z1862 104),(R (R Z5003 u12 12) u76 76),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2612 113),Z6058,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3465,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1360,Z4520,Z1360,Z1360⟩,⟨Z2136,Z5245,Z2136,Z2136⟩,⟨Z2770,Z6428,Z2770,Z2770⟩⟩,⟨⟨Z554,Z3735,Z554,Z554⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4785,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2254,Z5414,Z2254,Z2254⟩,⟨Z2942,(R (R Z6736 u24 24) u88 88),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3078 u64 64),Z7515,(R u65 Z27 65)⟩,⟨Z984,(R (R Z4055 u12 12) u76 76),Z984,Z984⟩,⟨Z1762,(R (R Z4951 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u113 Z2510 113),Z5785,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z179,(R u128 (R Z3315 u112 112) 128),Z179,Z179⟩,⟨(R Z1171 u24 24),Z4266,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1948 u40 40),(R (R Z5022 u12 12) u76 76),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2650,Z6182,Z2650,Z2650⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3536,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1395,Z4605,Z1395,Z1395⟩,⟨Z2176,Z5314,Z2176,Z2176⟩,⟨Z2789,(R (R Z6476 u24 24) u88 88),Z2789,Z2789⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3794,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),Z4814,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2297 45),Z5464,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2975,(R (R Z6825 u24 24) u88 88),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3094,Z7581,(R u1 Z44 1)⟩,⟨Z1018,(R (R Z4078 u12 12) u76 76),Z1018,Z1018⟩,⟨(R u103 Z1810 103),(R (R Z4968 u12 12) u76 76),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2527 49),Z5860,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3337,Z247,Z247⟩,⟨(R u29 Z1266 29),Z4316,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5045 u12 12) u76 76),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2673,(R (R Z6246 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z434 65),Z3618,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1417,(R Z4694 u112 112),Z1417,Z1417⟩,⟨Z2199,Z5341,Z2199,Z2199⟩,⟨(R u103 Z2827 103),Z6536,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112),Z3831,(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112)⟩,⟨(R u29 Z1569 29),Z4847,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2322 109),Z5508,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2995,Z6867,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3176,(R (R Z7668 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R (R Z4100 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,(R (R (R Z4986 u12 12) u76 76) u112 112),Z1846,Z1846⟩,⟨Z2574,Z5996,Z2574,Z2574⟩⟩,⟨⟨Z292,Z3395,Z292,Z292⟩,⟨Z1329,Z4412,Z1329,Z1329⟩,⟨(R u104 Z2069 104),Z5201,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2734,Z6364,Z2734,Z2734⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3665,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1450,(R (R Z4740 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2232,(R Z5377 u112 112),Z2232,Z2232⟩,⟨(R u128 Z2871 128),Z6596,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z907,Z3874,Z907,Z907⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4899,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5614,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3031,(R (R Z7109 u24 24) u88 88),Z3031,Z3031⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3055,Z7498,(R u1 Z9 1)⟩,⟨Z959,Z3990,Z959,Z959⟩,⟨Z1737,(R (R Z4938 u12 12) u76 76),Z1737,Z1737⟩,⟨(R (R Z2458 u16 16) u64 64),Z5723,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z141,(R u128 Z3292 128),Z141,Z141⟩,⟨(R (R Z1142 u88 88) u94 94),Z4194,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1871,(R (R Z5008 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z6092,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3495,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1370,Z4556,Z1370,Z1370⟩,⟨Z2152,Z5274,Z2152,Z2152⟩,⟨Z2775,Z6444,Z2775,Z2775⟩⟩,⟨⟨Z558,Z3760,Z558,Z558⟩,⟨(R u93 Z1492 93),Z4795,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2265 u12 12),Z5429,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2952,Z6796,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3082,Z7532,(R u65 Z31 65)⟩,⟨Z989,(R (R Z4062 u12 12) u76 76),Z989,Z989⟩,⟨Z1785,(R (R Z4955 u12 12) u76 76),Z1785,Z1785⟩,⟨(R u113 Z2514 113),Z5801,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3319,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1187,Z4275,Z1187,Z1187⟩,⟨(R u104 Z1963 104),(R (R Z5026 u12 12) u76 76),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2654,Z6192,Z2654,Z2654⟩⟩,⟨⟨(R u104 Z383 104),Z3572,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1402,Z4620,Z1402,Z1402⟩,⟨Z2180,Z5324,Z2180,Z2180⟩,⟨Z2796,(R (R Z6484 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z3800,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z4824,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2304 45),Z5490,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2982,Z6832,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3098,(R (R Z7634 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1025,(R (R Z4083 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1821,(R (R Z4973 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2531 49),Z5956,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3351,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1286 93),Z4332,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2015 103),(R (R (R Z5049 u12 12) u76 76) u112 112),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2677,Z6260,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z447 65),Z3633,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,Z4712,Z1424,Z1424⟩,⟨Z2212,Z5346,Z2212,Z2212⟩,⟨Z2831,Z6548,Z2831,Z2831⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3848,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z4858,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2326 109),Z5531,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2999,(R (R Z6977 u24 24) u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 Z3195 128),(R (R Z7683 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4104 u12 12) u76 76) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1850 104),(R (R Z4990 u12 12) u76 76),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2578 49),Z6006,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3424,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1341,(R Z4452 u112 112),Z1341,Z1341⟩,⟨Z2083,Z5206,Z2083,Z2083⟩,⟨Z2743,Z6376,Z2743,Z2743⟩⟩,⟨⟨Z512,Z3675,Z512,Z512⟩,⟨(R Z1462 u76 76),(R (R Z4745 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2238,Z5381,Z2238,Z2238⟩,⟨(R u104 Z2878 104),Z6640,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z923,Z3878,Z923,Z923⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z4921 u12 12) u76 76),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R (R Z2381 u78 78) u112 112),Z5640,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3035,(R (R Z7116 u24 24) u88 88),Z3035,Z3035⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3062,(R (R Z7505 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z968,Z4016,Z968,Z968⟩,⟨Z1753,(R (R Z4942 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u49 Z2490 49),Z5772,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z162 u12 12),(R u128 Z3299 128),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4216,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 Z1905 109),(R (R Z5012 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2633,(R (R Z6124 u24 24) u88 88),Z2633,Z2633⟩⟩,⟨⟨Z343,Z3501,Z343,Z343⟩,⟨Z1380,Z4580,Z1380,Z1380⟩,⟨Z2164,(R Z5293 u112 112),Z2164,Z2164⟩,⟨Z2779,(R (R Z6456 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R Z562 u76 76),Z3764,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1496 93),Z4801,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2270,(R Z5438 u112 112),Z2270,Z2270⟩,⟨Z2959,Z6808,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3086,(R (R Z7568 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z997,(R (R Z4067 u12 12) u76 76),Z997,Z997⟩,⟨Z1789,(R (R Z4960 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2518 113),Z5841,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3324,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1196 u88 88),Z4292,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1969,(R (R (R Z5037 u12 12) u76 76) u112 112),Z1969,Z1969⟩,⟨Z2664,Z6208,Z2664,Z2664⟩⟩,⟨⟨(R u80 Z390 80),Z3589,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1407,Z4672,Z1407,Z1407⟩,⟨Z2184,Z5328,Z2184,Z2184⟩,⟨(R Z2810 u39 39),Z6500,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 Z755 80),Z3818,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),Z4828,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),Z5497,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2987,Z6842,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u45 (R u29 Z3121 29) 45),(R (R Z7640 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1035,(R (R Z4087 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1828,(R (R Z4977 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2551 113),Z5976,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3359,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1299 93),(R Z4352 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2029 103),(R (R Z5053 u12 12) u76 76),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2682 49),Z6280,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z465 14),Z3642,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1435,Z4724,Z1435,Z1435⟩,⟨Z2220,Z5351,Z2220,Z2220⟩,⟨Z2840,Z6564,Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3855,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z4866,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2331 45),Z5588,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3011,Z7055,Z3011,Z3011⟩⟩⟩,⟨⟨⟨Z113,Z3211,Z7715,Z113⟩,⟨Z1091,(R (R Z4108 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1854,(R (R Z4995 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 Z2588 49),Z6020,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z303,Z3452,Z303,Z303⟩,⟨Z1348,Z4468,Z1348,Z1348⟩,⟨Z2107,Z5213,Z2107,Z2107⟩,⟨Z2749,(R (R Z6404 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨Z530,Z3710,Z530,Z530⟩,⟨(R u29 Z1468 29),(R (R Z4749 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,Z5397,Z2242,Z2242⟩,⟨(R u49 Z2895 49),Z6660,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z928,Z3882,Z928,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4925 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2386 45),Z5651,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3042,(R (R Z7227 u24 24) u88 88),Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3072,(R (R Z7509 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z972,Z4040,Z972,Z972⟩,⟨Z1758,(R (R (R Z4947 u12 12) u76 76) u112 112),Z1758,Z1758⟩,⟨(R u113 Z2506 113),(R Z5779 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z166 u12 12),(R u128 Z3308 128),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1164,Z4251,Z1164,Z1164⟩,⟨Z1924,(R (R Z5017 u12 12) u76 76),Z1924,Z1924⟩,⟨Z2645,Z6160,Z2645,Z2645⟩⟩,⟨⟨Z347,Z3527,Z347,Z347⟩,⟨Z1384,Z4596,Z1384,Z1384⟩,⟨Z2171,(R Z5306 u112 112),Z2171,Z2171⟩,⟨Z2783,(R (R Z6468 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3771,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z4810,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2290 u76 76) u112 112),Z5452,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z2964,(R (R Z6819 u24 24) u88 88),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z3090 128),(R (R Z7574 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z1004,(R (R Z4073 u12 12) u76 76),Z1004,Z1004⟩,⟨(R u103 Z1798 103),(R (R Z4964 u12 12) u76 76),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2523 49),(R Z5846 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3328,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,Z4302,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5041 u12 12) u76 76),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2669,Z6224,Z2669,Z2669⟩⟩,⟨⟨Z406,Z3614,Z406,Z406⟩,⟨Z1411,Z4688,Z1411,Z1411⟩,⟨Z2188,Z5337,Z2188,Z2188⟩,⟨Z2820,Z6520,Z2820,Z2820⟩⟩,⟨⟨Z776,Z3826,Z776,Z776⟩,⟨(R u29 Z1565 29),Z4836,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2318 109),Z5504,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2991,Z6853,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z87,(R u109 (R u93 Z3150 93) 109),(R (R Z7646 u24 24) u88 88),Z87⟩,⟨Z1039,(R (R Z4096 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1838,(R (R Z4981 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2555 113),Z5988,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z276,Z3385,Z276,Z276⟩,⟨Z1321,Z4366,Z1321,Z1321⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5194,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u113 Z2708 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3649,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1443,(R (R Z4736 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2225,Z5361,Z2225,Z2225⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z6580,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z883,Z3864,Z883,Z883⟩,⟨(R (R Z1627 u16 16) u24 24),Z4885,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2335 45),Z5610,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3018,Z7089,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3233 u64 64),Z7735,(R u65 Z118 65)⟩,⟨(R Z1116 u24 24),(R (R Z4113 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1858,(R (R Z4999 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6036,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z317,Z3458,Z317,Z317⟩,⟨(R Z1355 u94 94),Z4504,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2121 109),Z5221,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2757,Z6414,Z2757,Z2757⟩⟩,⟨⟨(R Z536 u12 12),Z3725,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1473 29),Z4777,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,(R Z5409 u112 112),Z2247,Z2247⟩,⟨(R u113 Z2928 113),Z6692,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z932,Z3886,Z932,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4930 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5671,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3046,(R (R Z7332 u24 24) u88 88),Z3046,Z3046⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3051,(R (R Z7489 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z953,(R (R Z3976 u12 12) u76 76),Z953,Z953⟩,⟨Z1734,(R (R Z4935 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u109 Z2424 109),(R Z5699 u112 112),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z129 65),(R u128 Z3245 128),Z7776,(R u65 Z129 65)⟩,⟨Z1127,(R (R Z4118 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u104 Z1863 104),(R (R Z5005 u12 12) u76 76),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2613 113),Z6074,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z331,Z3488,Z331,Z331⟩,⟨Z1364,Z4540,Z1364,Z1364⟩,⟨Z2144,(R Z5253 u112 112),Z2144,Z2144⟩,⟨Z2771,Z6432,Z2771,Z2771⟩⟩,⟨⟨Z555,Z3756,Z555,Z555⟩,⟨(R u93 Z1489 93),Z4787,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2256,Z5417,Z2256,Z2256⟩,⟨Z2946,(R (R Z6752 u24 24) u88 88),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3079 128),Z7519,(R u65 Z28 65)⟩,⟨Z985,(R (R Z4056 u12 12) u76 76),Z985,Z985⟩,⟨Z1763,(R (R Z4952 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u113 Z2511 113),Z5786,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z183,(R u128 (R Z3316 u112 112) 128),Z183,Z183⟩,⟨(R Z1172 u24 24),Z4270,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u104 Z1951 104),(R (R Z5023 u12 12) u76 76),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2651,Z6184,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3540,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1396,Z4612,Z1396,Z1396⟩,⟨Z2177,Z5315,Z2177,Z2177⟩,⟨Z2791,(R (R Z6478 u24 24) u88 88),Z2791,Z2791⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3795,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4817,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2300 45),Z5470,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2976,(R (R Z6826 u24 24) u88 88),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3095 128),Z7585,(R u1 Z45 1)⟩,⟨Z1019,(R (R Z4079 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1815,(R (R Z4969 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u49 Z2528 49),(R Z5865 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3339,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1267 29),Z4318,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z5046 u12 12) u76 76),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2674,(R (R Z6248 u24 24) u88 88),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z440 65),Z3619,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,(R Z4696 u112 112),Z1418,Z1418⟩,⟨Z2209,Z5342,Z2209,Z2209⟩,⟨Z2828,Z6542,Z2828,Z2828⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u112 112),Z3832,(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112)⟩,⟨(R u93 Z1580 93),Z4848,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2323 109),Z5523,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2996,(R (R Z6947 u24 24) u88 88),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3180 u64 64),(R (R Z7669 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),(R (R (R Z4101 u12 12) u76 76) u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,(R (R Z4987 u12 12) u76 76),Z1847,Z1847⟩,⟨Z2575,Z6002,Z2575,Z2575⟩⟩,⟨⟨(R Z294 u78 78),Z3399,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1330,Z4416,Z1330,Z1330⟩,⟨(R u104 Z2072 104),(R Z5203 u112 112),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2736,Z6366,Z2736,Z2736⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3668,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1452,(R (R Z4741 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2235,Z5378,Z2235,Z2235⟩,⟨(R u104 Z2872 104),Z6630,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z920,Z3875,Z920,Z920⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4900,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2360 109),Z5615,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3032,(R (R Z7111 u24 24) u88 88),Z3032,Z3032⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3056,(R (R Z7501 u24 24) u88 88),(R u1 Z10 1)⟩,⟨Z960,Z3996,Z960,Z960⟩,⟨Z1749,(R (R Z4939 u12 12) u76 76),Z1749,Z1749⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5768,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z147,(R u128 Z3294 128),Z147,Z147⟩,⟨(R (R Z1143 u88 88) u94 94),Z4196,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u45 Z1879 45),(R (R Z5009 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2617 113),Z6108,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,Z3496,Z340,Z340⟩,⟨Z1374,Z4561,Z1374,Z1374⟩,⟨Z2156,Z5275,Z2156,Z2156⟩,⟨Z2776,(R (R Z6450 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R Z559 u76 76),Z3761,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1493 93),Z4796,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2266 u12 12),Z5431,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2953,Z6799,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3083 128),Z7533,(R u65 Z32 65)⟩,⟨Z991,(R (R Z4064 u12 12) u76 76),Z991,Z991⟩,⟨(R Z1786 u39 39),(R (R Z4956 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2515 113),Z5804,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z190,Z3320,Z190,Z190⟩,⟨Z1191,Z4276,Z1191,Z1191⟩,⟨(R u104 Z1964 104),(R (R Z5027 u12 12) u76 76),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2661,Z6194,Z2661,Z2661⟩⟩,⟨⟨(R u80 Z384 80),Z3575,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1403,Z4652,Z1403,Z1403⟩,⟨Z2181,Z5325,Z2181,Z2181⟩,⟨Z2802,(R (R Z6486 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z3801,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z4825,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2306 45),Z5492,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2984,Z6836,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3102,(R (R Z7636 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1029,(R (R Z4084 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1822,(R (R (R Z4974 u12 12) u76 76) u112 112),Z1822,Z1822⟩,⟨(R u49 Z2532 49),Z5960,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3352,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1287 93),Z4334,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2016 103),(R (R (R Z5050 u12 12) u76 76) u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2678,Z6268,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z452 65),Z3637,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1426,Z4713,Z1426,Z1426⟩,⟨Z2217,(R Z5347 u112 112),Z2217,Z2217⟩,⟨(R u103 Z2832 103),Z6552,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3849,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z4859,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2328 109),(R Z5567 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3005,Z6996,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u128 Z3196 128),Z7688,(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R (R Z4105 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1851 104),(R (R Z4991 u12 12) u76 76),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2579 49),Z6008,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3427,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1342,Z4454,Z1342,Z1342⟩,⟨(R u45 Z2084 45),Z5207,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2745,Z6392,Z2745,Z2745⟩⟩,⟨⟨Z524,Z3677,Z524,Z524⟩,⟨(R Z1463 u76 76),(R (R (R Z4746 u12 12) u76 76) u112 112),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2239,(R Z5385 u112 112),Z2239,Z2239⟩,⟨(R u128 (R u104 Z2880 104) 128),Z6644,(R u128 (R u104 Z2880 104) 128),(R u128 (R u104 Z2880 104) 128)⟩⟩,⟨⟨Z924,Z3879,Z924,Z924⟩,⟨Z1659,(R (R Z4922 u12 12) u76 76),Z1659,Z1659⟩,⟨Z2382,Z5642,Z2382,Z2382⟩,⟨Z3037,Z7131,Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3066,(R (R Z7506 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z969,Z4024,Z969,Z969⟩,⟨Z1754,(R (R Z4943 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u49 Z2492 49),Z5775,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z163 u12 12),(R u128 Z3301 128),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1148,Z4220,Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R (R Z5014 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2639,Z6144,Z2639,Z2639⟩⟩,⟨⟨(R u103 Z344 103),Z3503,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1381,Z4584,Z1381,Z1381⟩,⟨Z2165,Z5302,Z2165,Z2165⟩,⟨Z2780,(R (R Z6458 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z563 u76 76),Z3765,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1497 93),Z4803,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2271,Z5441,Z2271,Z2271⟩,⟨Z2961,Z6811,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3087,(R (R Z7569 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z998,(R (R Z4068 u12 12) u76 76),Z998,Z998⟩,⟨(R Z1791 u39 39),(R (R (R Z4961 u12 12) u76 76) u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2519 113),Z5842,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,Z3325,Z194,Z194⟩,⟨(R Z1197 u88 88),(R Z4294 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1970,(R (R Z5038 u12 12) u76 76),Z1970,Z1970⟩,⟨Z2665,Z6210,Z2665,Z2665⟩⟩,⟨⟨(R u104 Z392 104),Z3591,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1408,(R Z4676 u112 112),Z1408,Z1408⟩,⟨Z2185,Z5330,Z2185,Z2185⟩,⟨(R u103 Z2816 103),Z6508,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 Z757 80),Z3820,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1556 29),Z4831,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2315 109),(R Z5499 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2988,Z6849,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u45 (R u29 Z3125 29) 45),(R (R Z7641 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),(R (R Z4088 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1832,(R (R Z4978 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u113 Z2552 113),Z5980,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3372,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1304,Z4358,Z1304,Z1304⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5054 u12 12) u76 76),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u49 Z2687 49),Z6284,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u14 Z466 14),Z3644,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1437 u12 12),Z4732,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2222,Z5353,Z2222,Z2222⟩,⟨Z2841,Z6574,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3857,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z4867,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2332 45),Z5592,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3012,(R (R Z7056 u24 24) u88 88),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3228,Z7716,(R u65 Z115 65)⟩,⟨Z1095,(R (R Z4110 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u104 Z1855 104),(R (R Z4996 u12 12) u76 76),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2589 49),Z6024,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z306,Z3454,Z306,Z306⟩,⟨Z1349,Z4472,Z1349,Z1349⟩,⟨(R u109 Z2110 109),(R Z5217 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2750,Z6408,Z2750,Z2750⟩⟩,⟨⟨Z531,Z3715,Z531,Z531⟩,⟨(R u29 Z1469 29),(R (R Z4750 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2243,(R Z5398 u112 112),Z2243,Z2243⟩,⟨(R u49 Z2907 49),Z6664,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z929,Z3883,Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4926 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2394 45),Z5652,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3043,Z7275,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3073 u64 64),(R (R Z7510 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z979,Z4044,Z979,Z979⟩,⟨Z1759,(R (R Z4948 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u113 Z2507 113),(R Z5780 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z167 u12 12),(R u128 (R Z3311 u112 112) 128),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1167,Z4252,Z1167,Z1167⟩,⟨Z1943,(R (R Z5018 u12 12) u76 76),Z1943,Z1943⟩,⟨Z2646,Z6172,Z2646,Z2646⟩⟩,⟨⟨Z353,Z3528,Z353,Z353⟩,⟨Z1385,Z4600,Z1385,Z1385⟩,⟨Z2173,Z5308,Z2173,Z2173⟩,⟨Z2784,(R (R Z6470 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3773,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z4811,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2291 u76 76) u112 112),Z5453,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z2965,(R (R Z6820 u24 24) u88 88),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3091 128),(R (R Z7575 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1005,(R (R Z4074 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1799,(R (R Z4965 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u49 Z2524 49),Z5851,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3331,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z4306,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R (R Z5042 u12 12) u76 76) u112 112),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2670,Z6228,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z408 1),Z3615,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,Z4691,Z1412,Z1412⟩,⟨Z2189,Z5338,Z2189,Z2189⟩,⟨(R u103 Z2821 103),Z6524,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 Z811 80),Z3827,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1566 29),Z4837,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2319 109),Z5505,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2992,Z6863,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z88,(R u109 (R u93 Z3151 93) 109),(R (R Z7653 u24 24) u88 88),Z88⟩,⟨(R Z1040 u88 88),(R (R Z4097 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1839 u40 40),(R (R Z4982 u12 12) u76 76),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2556 113),Z5990,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z283,Z3388,Z283,Z283⟩,⟨Z1322,Z4368,Z1322,Z1322⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5195,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u113 Z2713 113),Z6358,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z495,Z3651,Z495,Z495⟩,⟨Z1444,(R (R Z4737 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2229,Z5363,Z2229,Z2229⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z6584,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z894,Z3866,Z894,Z894⟩,⟨(R (R Z1628 u24 24) u64 64),Z4887,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5611,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3023,(R (R Z7095 u24 24) u88 88),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3234 u64 64),Z7736,(R u65 Z125 65)⟩,⟨(R Z1117 u24 24),(R (R Z4114 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1859,(R (R Z5000 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6046,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3460,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1356 u94 94),Z4508,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2122 109),(R Z5230 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2762,Z6416,Z2762,Z2762⟩⟩,⟨⟨Z538,Z3726,Z538,Z538⟩,⟨(R u29 Z1474 29),Z4781,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2248,(R Z5410 u112 112),Z2248,Z2248⟩,⟨(R u113 Z2933 113),Z6696,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z933,Z3950,Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4931 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2420 109),Z5674,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3047,(R (R Z7334 u24 24) u88 88),Z3047,Z3047⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3052,Z7491,(R u1 Z6 1)⟩,⟨Z954,Z3984,Z954,Z954⟩,⟨Z1735,(R (R Z4936 u12 12) u76 76),Z1735,Z1735⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5701 u112 112),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z130 65),Z3263,Z7820,(R u65 Z130 65)⟩,⟨Z1128,(R (R Z4119 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1864,(R (R Z5006 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z6076,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z334,Z3489,Z334,Z334⟩,⟨Z1368,Z4548,Z1368,Z1368⟩,⟨Z2150,Z5268,Z2150,Z2150⟩,⟨Z2773,Z6436,Z2773,Z2773⟩⟩,⟨⟨Z556,Z3758,Z556,Z556⟩,⟨(R u93 Z1490 93),Z4790,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2259,Z5424,Z2259,Z2259⟩,⟨Z2947,Z6758,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3080,Z7522,(R u65 Z29 65)⟩,⟨Z986,(R (R Z4058 u12 12) u76 76),Z986,Z986⟩,⟨Z1765,(R (R Z4953 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z5787,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z186,Z3317,Z186,Z186⟩,⟨(R Z1173 u24 24),Z4273,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 Z1961 104),(R (R (R Z5024 u12 12) u76 76) u112 112),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2652,(R (R Z6186 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨Z380,Z3559,Z380,Z380⟩,⟨Z1400,Z4616,Z1400,Z1400⟩,⟨Z2178,Z5318,Z2178,Z2178⟩,⟨Z2792,(R (R Z6480 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3797,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1507 29),Z4819,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2302 45),Z5472,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2978,Z6829,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3096 128),Z7588,(R u65 Z62 65)⟩,⟨Z1023,(R (R Z4080 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1818,(R (R Z4970 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2529 49),(R Z5867 u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z251,Z3341,Z251,Z251⟩,⟨Z1278,Z4320,Z1278,Z1278⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R (R Z5047 u12 12) u76 76) u112 112),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2675,Z6252,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z441 65),Z3620,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1420,(R Z4704 u112 112),Z1420,Z1420⟩,⟨Z2210,Z5343,Z2210,Z2210⟩,⟨(R u103 Z2829 103),Z6544,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u112 112),Z3843,(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112)⟩,⟨(R u93 Z1581 93),Z4852,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),(R Z5527 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2997,(R (R Z6971 u24 24) u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3181 u64 64),(R (R Z7673 u24 24) u88 88),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4102 u12 12) u76 76) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R (R Z4988 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u49 Z2576 49),Z6003,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3413,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1335,Z4436,Z1335,Z1335⟩,⟨(R u104 Z2075 104),Z5204,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2737,Z6368,Z2737,Z2737⟩⟩,⟨⟨(R Z509 u76 76),Z3670,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1454,(R (R Z4742 u12 12) u76 76),Z1454,Z1454⟩,⟨Z2236,Z5379,Z2236,Z2236⟩,⟨(R u128 (R u104 Z2874 104) 128),Z6632,(R u128 (R u104 Z2874 104) 128),(R u128 (R u104 Z2874 104) 128)⟩⟩,⟨⟨Z921,Z3876,Z921,Z921⟩,⟨(R u128 Z1639 128),Z4902,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2361 109),Z5616,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3033,(R (R Z7112 u24 24) u88 88),Z3033,Z3033⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3060,(R (R Z7502 u24 24) u88 88),(R u1 Z11 1)⟩,⟨Z962,Z4010,Z962,Z962⟩,⟨Z1751,(R (R Z4940 u12 12) u76 76),Z1751,Z1751⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5770,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z148,(R u128 Z3295 128),Z148,Z148⟩,⟨(R (R Z1145 u88 88) u94 94),Z4200,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z1894 u39 39),(R (R Z5010 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2626,Z6116,Z2626,Z2626⟩⟩,⟨⟨(R u103 Z341 103),Z3498,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1375,Z4564,Z1375,Z1375⟩,⟨Z2157,Z5282,Z2157,Z2157⟩,⟨Z2777,(R (R Z6452 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R Z560 u76 76),Z3762,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1494 93),Z4798,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2267 u12 12),Z5433,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2957,Z6803,Z2957,Z2957⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3084 128),Z7536,(R u65 Z34 65)⟩,⟨Z992,(R (R Z4065 u12 12) u76 76),Z992,Z992⟩,⟨(R Z1787 u39 39),(R (R Z4957 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2516 113),(R Z5810 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3321,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1193,Z4278,Z1193,Z1193⟩,⟨(R u104 Z1965 104),(R (R Z5028 u12 12) u76 76),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2662,Z6196,Z2662,Z2662⟩⟩,⟨⟨(R u104 Z386 104),Z3581,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1404,(R Z4653 u112 112),Z1404,Z1404⟩,⟨Z2182,Z5326,Z2182,Z2182⟩,⟨Z2805,(R (R Z6488 u24 24) u88 88),Z2805,Z2805⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3811,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1553,Z4826,Z1553,Z1553⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5493,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2985,Z6839,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3105,(R (R Z7637 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1030,(R (R Z4085 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1826,(R (R Z4975 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2549 113),Z5964,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3355,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1292 93),Z4336,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2021 103),(R (R Z5051 u12 12) u76 76),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2679,Z6272,Z2679,Z2679⟩⟩,⟨⟨Z455,Z3639,Z455,Z455⟩,⟨Z1428,Z4716,Z1428,Z1428⟩,⟨Z2218,Z5348,Z2218,Z2218⟩,⟨(R u103 Z2833 103),Z6556,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3850,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z4861,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2329,(R Z5578 u112 112),Z2329,Z2329⟩,⟨Z3006,Z7003,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u128 Z3198 128),Z7698,(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R (R Z4106 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,(R (R Z4992 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u49 Z2586 49),Z6012,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3430,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1343,Z4462,Z1343,Z1343⟩,⟨(R u45 Z2095 45),Z5208,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2746,Z6396,Z2746,Z2746⟩⟩,⟨⟨Z525,Z3706,Z525,Z525⟩,⟨(R Z1464 u76 76),(R (R Z4747 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2240,Z5386,Z2240,Z2240⟩,⟨(R u128 (R u104 Z2883 104) 128),Z6648,(R u128 (R u104 Z2883 104) 128),(R u128 (R u104 Z2883 104) 128)⟩⟩,⟨⟨Z926,Z3880,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4923 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),(R Z5645 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3038,(R (R Z7203 u24 24) u88 88),Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3067,(R (R Z7507 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z970,(R Z4032 u112 112),Z970,Z970⟩,⟨Z1755,(R (R Z4945 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z5776,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z164,(R u128 Z3303 128),Z164,Z164⟩,⟨Z1160,(R Z4236 u112 112),Z1160,Z1160⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5015 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2642,Z6148,Z2642,Z2642⟩⟩,⟨⟨(R u103 Z345 103),Z3505,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1382,Z4588,Z1382,Z1382⟩,⟨Z2166,(R Z5303 u112 112),Z2166,Z2166⟩,⟨Z2781,(R (R Z6460 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z564,Z3767,Z564,Z564⟩,⟨(R u93 Z1498 93),(R Z4808 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2276,Z5442,Z2276,Z2276⟩,⟨Z2962,Z6815,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3088,(R (R Z7571 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z999,(R (R Z4070 u12 12) u76 76),Z999,Z999⟩,⟨(R u103 Z1796 103),(R (R Z4962 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2521 113),(R Z5843 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),(R Z4296 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,(R (R Z5039 u12 12) u76 76),Z1975,Z1975⟩,⟨Z2667,Z6212,Z2667,Z2667⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3596,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1409,Z4680,Z1409,Z1409⟩,⟨Z2186,Z5333,Z2186,Z2186⟩,⟨Z2817,Z6512,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z758 80),Z3821,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1557 29),(R Z4833 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2316 109),(R Z5502 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,Z6850,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 (R u93 Z3141 93) 109),(R (R Z7643 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R Z1037 u88 88),(R (R Z4094 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1833,(R (R Z4979 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R Z5982 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3382,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1307,Z4362,Z1307,Z1307⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5055 u12 12) u76 76),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u49 Z2693 49),Z6288,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u14 Z476 14),Z3645,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1440,(R (R Z4734 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2223,(R Z5358 u112 112),Z2223,Z2223⟩,⟨(R (R Z2861 u40 40) u64 64),Z6576,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3860,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z4869,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5598,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3016,(R (R Z7083 u24 24) u88 88),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3229,Z7730,(R u65 Z116 65)⟩,⟨Z1105,(R (R Z4111 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u104 Z1856 104),(R (R (R Z4997 u12 12) u76 76) u112 112),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2590 49),Z6030,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z308,Z3455,Z308,Z308⟩,⟨Z1353,Z4476,Z1353,Z1353⟩,⟨(R u109 Z2115 109),Z5218,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2752,Z6410,Z2752,Z2752⟩⟩,⟨⟨Z532,Z3716,Z532,Z532⟩,⟨(R u29 Z1470 29),Z4771,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2244,(R Z5403 u112 112),Z2244,Z2244⟩,⟨(R u113 Z2921 113),Z6668,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z930,Z3884,Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4927 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2395 45),Z5668,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3044,(R (R Z7308 u24 24) u88 88),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3075 u64 64),Z7512,(R u65 Z25 65)⟩,⟨Z980,Z4047,Z980,Z980⟩,⟨Z1760,(R (R Z4949 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u113 Z2508 113),Z5783,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z173,(R u128 (R Z3313 u112 112) 128),Z173,Z173⟩,⟨(R Z1169 u24 24),Z4254,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1945 u40 40),(R (R Z5019 u12 12) u76 76),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2647,Z6178,Z2647,Z2647⟩⟩,⟨⟨Z354,Z3531,Z354,Z354⟩,⟨Z1386,(R Z4602 u112 112),Z1386,Z1386⟩,⟨Z2174,Z5309,Z2174,Z2174⟩,⟨Z2786,(R (R Z6472 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3774,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4812,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2293 u76 76) u112 112),Z5460,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2967,(R (R Z6822 u24 24) u88 88),Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3092,(R (R Z7576 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1009,(R (R Z4075 u12 12) u76 76),Z1009,Z1009⟩,⟨(R u103 Z1808 103),(R (R Z4966 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2525 49),Z5852,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3333,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z4310,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5043 u12 12) u76 76),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2671,Z6240,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z414 1),Z3616,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,Z4692,Z1413,Z1413⟩,⟨Z2197,Z5339,Z2197,Z2197⟩,⟨Z2822,Z6528,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z3829,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u29 Z1567 29),Z4839,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2320 109),Z5506,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2993,Z6864,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3158,(R (R Z7654 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R Z1041 u88 88),(R (R Z4098 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1844 u40 40),(R (R Z4984 u12 12) u76 76),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2557 113),Z5992,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z285,Z3390,Z285,Z285⟩,⟨Z1323,Z4388,Z1323,Z1323⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5196,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u113 Z2714 113),Z6360,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z505,Z3654,Z505,Z505⟩,⟨Z1446,(R (R Z4738 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2230,Z5375,Z2230,Z2230⟩,⟨Z2867,Z6588,Z2867,Z2867⟩⟩,⟨⟨Z905,Z3868,Z905,Z905⟩,⟨(R (R Z1629 u16 16) u64 64),Z4888,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),(R Z5612 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3028,(R (R Z7107 u24 24) u88 88),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3235 u64 64),Z7738,(R u65 Z126 65)⟩,⟨(R Z1118 u24 24),(R (R Z4115 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,(R (R Z5001 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u113 Z2604 113),(R (R Z6054 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3462,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R Z1358 u94 94),Z4512,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2128 109),Z5237,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2764,Z6422,Z2764,Z2764⟩⟩,⟨⟨Z550,Z3729,Z550,Z550⟩,⟨(R u29 Z1476 29),Z4782,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2250,(R Z5411 u112 112),Z2250,Z2250⟩,⟨(R u113 Z2934 113),Z6704,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z934,(R (R Z3973 u12 12) u76 76),Z934,Z934⟩,⟨Z1712,(R (R (R Z4932 u12 12) u76 76) u112 112),Z1712,Z1712⟩,⟨(R u109 Z2421 109),Z5695,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3048,(R (R Z7336 u24 24) u88 88),Z3048,Z3048⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3054,Z7494,(R u1 Z8 1)⟩,⟨Z958,Z3986,Z958,Z958⟩,⟨Z1736,(R (R Z4937 u12 12) u76 76),Z1736,Z1736⟩,⟨(R (R Z2457 u16 16) u40 40),Z5703,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z139,(R u128 Z3291 128),Z7830,Z139⟩,⟨Z1140,(R (R Z4120 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1868,(R (R (R Z5007 u12 12) u76 76) u112 112),Z1868,Z1868⟩,⟨(R u113 Z2615 113),Z6080,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3493,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1369,Z4552,Z1369,Z1369⟩,⟨Z2151,Z5270,Z2151,Z2151⟩,⟨Z2774,Z6440,Z2774,Z2774⟩⟩,⟨⟨Z557,Z3759,Z557,Z557⟩,⟨(R u93 Z1491 93),Z4792,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2263,(R Z5426 u112 112),Z2263,Z2263⟩,⟨Z2950,(R (R Z6794 u24 24) u88 88),Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3081,Z7525,(R u65 Z30 65)⟩,⟨Z988,(R (R Z4061 u12 12) u76 76),Z988,Z988⟩,⟨Z1773,(R (R Z4954 u12 12) u76 76),Z1773,Z1773⟩,⟨(R u113 Z2513 113),Z5800,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3318,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1186,Z4274,Z1186,Z1186⟩,⟨(R u104 Z1962 104),(R (R Z5025 u12 12) u76 76),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2653,(R (R Z6188 u24 24) u88 88),Z2653,Z2653⟩⟩,⟨⟨(R u80 Z381 80),Z3566,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1401,Z4619,Z1401,Z1401⟩,⟨Z2179,Z5320,Z2179,Z2179⟩,⟨Z2794,(R (R Z6482 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z724,Z3799,Z724,Z724⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4823,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2303 45),(R Z5476 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,Z6830,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3097 128),(R (R Z7633 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z1024,(R (R Z4082 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1820,(R (R Z4972 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2530 49),Z5869,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3349,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1281 93),Z4322,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R (R Z5048 u12 12) u76 76) u112 112),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2676,Z6256,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z446 65),Z3632,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1422,(R Z4708 u112 112),Z1422,Z1422⟩,⟨Z2211,Z5345,Z2211,Z2211⟩,⟨(R u103 Z2830 103),Z6546,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u76 76) u78 78) 80) u112 112),Z3847,(R (R u80 (R (R Z829 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z829 u76 76) u78 78) 80) u112 112)⟩,⟨(R u93 Z1582 93),Z4855,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2325 109),Z5530,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2998,(R (R Z6975 u24 24) u88 88),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3182 u64 64),(R (R Z7674 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4103 u12 12) u76 76) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1849 104),(R (R Z4989 u12 12) u76 76),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2577 49),Z6004,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z296,Z3417,Z296,Z296⟩,⟨Z1336,Z4442,Z1336,Z1336⟩,⟨(R (R u104 Z2082 104) u112 112),Z5205,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨Z2742,Z6374,Z2742,Z2742⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3672,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1457,(R (R Z4744 u12 12) u76 76),Z1457,Z1457⟩,⟨Z2237,Z5380,Z2237,Z2237⟩,⟨(R u128 Z2877 128),Z6636,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z922,Z3877,Z922,Z922⟩,⟨(R u128 (R u80 Z1642 80) 128),Z4903,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2363 109),Z5618,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3034,(R (R Z7115 u24 24) u88 88),Z3034,Z3034⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3061,(R (R Z7503 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z967,Z4012,Z967,Z967⟩,⟨Z1752,(R (R Z4941 u12 12) u76 76),Z1752,Z1752⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5771,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z160,(R u128 Z3297 128),Z160,Z160⟩,⟨(R Z1146 u94 94),Z4212,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5011 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2628,(R (R Z6122 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z342 103),Z3500,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1376,Z4568,Z1376,Z1376⟩,⟨Z2159,Z5283,Z2159,Z2159⟩,⟨Z2778,(R (R Z6454 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z561 u76 76),Z3763,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1495 93),Z4799,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2268 u12 12),Z5436,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2958,(R (R Z6806 u24 24) u88 88),Z2958,Z2958⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3085 128),(R (R Z7567 u24 24) u88 88),Z35⟩,⟨Z993,(R (R Z4066 u12 12) u76 76),Z993,Z993⟩,⟨(R Z1788 u39 39),(R (R Z4959 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2517 113),Z5840,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3323,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1195 u88 88),Z4288,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 Z1966 104),(R (R Z5036 u12 12) u76 76),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2663,Z6200,Z2663,Z2663⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3585,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1406,(R Z4656 u112 112),Z1406,Z1406⟩,⟨Z2183,Z5327,Z2183,Z2183⟩,⟨Z2809,Z6496,Z2809,Z2809⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3813,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z4827,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),Z5495,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2986,Z6841,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 (R u29 Z3115 29) 45),(R (R Z7639 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1031,(R (R Z4086 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1827,(R (R Z4976 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2550 113),Z5968,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z3357,Z263,Z263⟩,⟨(R u93 Z1293 93),(R Z4350 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2022 103),(R (R Z5052 u12 12) u76 76),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2680,Z6276,Z2680,Z2680⟩⟩,⟨⟨Z459,Z3641,Z459,Z459⟩,⟨Z1431,Z4720,Z1431,Z1431⟩,⟨Z2219,Z5350,Z2219,Z2219⟩,⟨Z2835,Z6560,Z2835,Z2835⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3854,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z4865,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2330 45),(R Z5580 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3009,(R (R Z7041 u24 24) u88 88),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3209 u94 94),Z7702,(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),(R (R Z4107 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1853,(R (R Z4993 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2587 49),Z6016,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z3451,Z300,Z300⟩,⟨Z1347,Z4464,Z1347,Z1347⟩,⟨(R u45 Z2096 45),Z5212,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2748,(R (R Z6402 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨Z529,Z3708,Z529,Z529⟩,⟨(R Z1465 u76 76),(R (R Z4748 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2241,Z5389,Z2241,Z2241⟩,⟨Z2893,Z6656,Z2893,Z2893⟩⟩,⟨⟨Z927,Z3881,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4924 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2385 45),Z5647,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3041,(R (R Z7215 u24 24) u88 88),Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3068,(R (R Z7508 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z971,Z4036,Z971,Z971⟩,⟨Z1756,(R (R Z4946 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z5777,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z165 u12 12),(R u128 Z3305 128),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1161,Z4248,Z1161,Z1161⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5016 u12 12) u76 76) u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2644,Z6152,Z2644,Z2644⟩⟩,⟨⟨(R u103 Z346 103),Z3506,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1383,Z4593,Z1383,Z1383⟩,⟨Z2170,(R Z5304 u112 112),Z2170,Z2170⟩,⟨Z2782,(R (R Z6466 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3769,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1499 93) u94 94),Z4809,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨Z2282,Z5444,Z2282,Z2282⟩,⟨Z2963,(R (R Z6818 u24 24) u88 88),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3089 128),(R (R Z7572 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1003,(R (R Z4072 u12 12) u76 76),Z1003,Z1003⟩,⟨(R u103 Z1797 103),(R (R Z4963 u12 12) u76 76),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2522,(R Z5844 u112 112),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z3327,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z4298,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5040 u12 12) u76 76),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2668,Z6216,Z2668,Z2668⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3613,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1410,Z4684,Z1410,Z1410⟩,⟨Z2187,(R Z5335 u112 112),Z2187,Z2187⟩,⟨(R u103 Z2819 103),Z6516,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 Z759 80),Z3823,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1564 29),Z4834,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2317 109),Z5503,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2990,Z6851,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 (R u93 Z3147 93) 109),(R (R Z7645 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R Z1038 u88 88),(R (R Z4095 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1834,(R (R Z4980 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u113 Z2554 113),(R (R Z5984 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z270,Z3384,Z270,Z270⟩,⟨Z1316,Z4364,Z1316,Z1316⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z5056 u12 12) u76 76),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2705,(R (R Z6354 u24 24) u88 88),Z2705,Z2705⟩⟩,⟨⟨(R u14 Z478 14),Z3647,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1441,(R (R Z4735 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2224,Z5360,Z2224,Z2224⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z6578,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3861,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z4874,Z1606,Z1606⟩,⟨(R u45 Z2334 45),Z5608,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3017,Z7086,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3232 u64 64),Z7734,(R u65 Z117 65)⟩,⟨Z1114,(R (R Z4112 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u104 Z1857 104),(R (R Z4998 u12 12) u76 76),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2591 49),Z6034,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z314,Z3456,Z314,Z314⟩,⟨(R Z1354 u94 94),Z4492,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2116 109),Z5220,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2754,Z6412,Z2754,Z2754⟩⟩,⟨⟨(R Z534 u12 12),Z3719,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1472 29),Z4772,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2245,Z5406,Z2245,Z2245⟩,⟨(R u113 Z2927 113),Z6680,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z931,Z3885,Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4928 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2398 45),Z5669,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3045,(R (R Z7320 u24 24) u88 88),Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3077 u64 64),Z7513,(R u65 Z26 65)⟩,⟨Z983,Z4048,Z983,Z983⟩,⟨Z1761,(R (R Z4950 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z5784,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z177,(R u128 (R Z3314 u112 112) 128),Z177,Z177⟩,⟨(R Z1170 u24 24),Z4262,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1946 u40 40),(R (R Z5020 u12 12) u76 76),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2649,Z6180,Z2649,Z2649⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3534,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1394,(R Z4604 u112 112),Z1394,Z1394⟩,⟨Z2175,Z5312,Z2175,Z2175⟩,⟨Z2787,(R (R Z6474 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3793,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),Z4813,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2294 u76 76) u112 112),Z5463,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z2970,(R (R Z6823 u24 24) u88 88),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3093,Z7578,(R u1 Z43 1)⟩,⟨Z1017,(R (R Z4076 u12 12) u76 76),Z1017,Z1017⟩,⟨(R u103 Z1809 103),(R (R Z4967 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2526 49),(R Z5853 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3335,Z244,Z244⟩,⟨(R u29 Z1261 29),Z4314,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5044 u12 12) u76 76),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2672,Z6244,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z421 1),Z3617,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1414,(R Z4693 u112 112),Z1414,Z1414⟩,⟨Z2198,Z5340,Z2198,Z2198⟩,⟨(R u103 Z2823 103),Z6534,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R u80 (R (R Z825 u76 76) u78 78) 80) u112 112),Z3830,(R (R u80 (R (R Z825 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z825 u76 76) u78 78) 80) u112 112)⟩,⟨(R u29 Z1568 29),Z4842,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2321 109),Z5507,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2994,Z6866,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3175,(R (R Z7667 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1042,(R (R Z4099 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u104 Z1845 104),(R (R Z4985 u12 12) u76 76),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2558 113),Z5994,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z289,Z3393,Z289,Z289⟩,⟨Z1327,(R Z4404 u112 112),Z1327,Z1327⟩,⟨(R u104 Z2068 104),Z5198,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2731,Z6362,Z2731,Z2731⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3656,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1448,(R (R Z4739 u12 12) u76 76),Z1448,Z1448⟩,⟨Z2231,Z5376,Z2231,Z2231⟩,⟨(R u128 Z2868 128),Z6592,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z906,Z3873,Z906,Z906⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4898,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5613,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3029,(R (R Z7108 u24 24) u88 88),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 Z3242 128),Z7739,(R u65 Z127 65)⟩,⟨(R Z1119 u24 24),(R (R Z4116 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u104 Z1861 104),(R (R Z5002 u12 12) u76 76),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2605 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z3463,Z328,Z328⟩,⟨(R Z1359 u94 94),Z4516,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2133,Z5238,Z2133,Z2133⟩,⟨Z2769,Z6424,Z2769,Z2769⟩⟩,⟨⟨Z551,Z3733,Z551,Z551⟩,⟨(R u29 Z1477 29),Z4784,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2253,Z5413,Z2253,Z2253⟩,⟨(R u113 Z2939 113),Z6722,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z936,(R (R Z3974 u12 12) u76 76),Z936,Z936⟩,⟨Z1723,(R (R Z4933 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5696,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3049,(R (R Z7337 u24 24) u88 88),Z3049,Z3049⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39123 ok39123)
