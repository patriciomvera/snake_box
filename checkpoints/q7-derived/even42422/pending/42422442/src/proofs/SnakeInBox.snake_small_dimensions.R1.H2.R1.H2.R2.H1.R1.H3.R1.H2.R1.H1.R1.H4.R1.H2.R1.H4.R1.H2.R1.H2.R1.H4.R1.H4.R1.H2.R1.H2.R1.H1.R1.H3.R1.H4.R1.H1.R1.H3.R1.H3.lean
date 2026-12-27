import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s26090 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 8707800052675719594040) (lf 57349)) (node (lf 1368103) (lf 16913031292) (lf 1368103) (lf 1368103)) (node (lf 106115624272048) (lf 8855401012569777553438) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315726437) (lf 1062950677531951160) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033287691) (lf 3482023) (lf 5033287691) (lf 5033287691)) (node (lf 131403519221931) (lf 6715425574329711493144) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388872717) (lf 8855301942174068244526) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091627) (lf 8707610877302113878028) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516071190675) (lf 1008913529384468508) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 94568469331996) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 7527172407557188288576) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367919587536) (lf 8707908115977032499214) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12416393365) (lf 1080959579020197934) (lf 12416393365) (lf 12416393365)) (node (lf 1564851) (lf 7084324430306089467934) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 9372026971011221946454) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 7305793448880598712356) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597579) (lf 3359035) (lf 1071964472044535876) (lf 1597579)) (node (lf 15637815461) (lf 1144046257687216240) (lf 15637815461) (lf 15637815461)) (node (lf 97926681115943859833552900) (lf 9371729710346070769708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 138002668978256) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446959) (lf 105563317338136) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724033677) (lf 8265105211006091182126) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167116) (lf 7674728317161321299980) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230218758660702340) (lf 918821190502998046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322647) (lf 7527082315773431414812) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 8265096213702441074752) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549875) (lf 828743703887020052) (lf 16980549875) (lf 16980549875))) (node (node (lf 990895282651873420) (lf 918834390481076278) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 7895990176750040891422) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 1098963530625744908) (lf 8523620447) (lf 8523620447)) (node (lf 70927023841393) (lf 9076590809066900946982) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 1071971069114302544) (lf 11074117765)) (node (lf 59926403964965) (lf 6346391613663047041048) (lf 59926403964965) (lf 59926403964965)) (node (lf 118210990497927) (lf 7896107278036934131756) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 7305550241306580729868) (lf 16577781959) (lf 16577781959))) (node (node (lf 95667109314694) (lf 774708756306296856) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466419) (lf 116558433779736) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 8265042163909842763828) (lf 6510223433) (lf 6510223433)) (node (lf 1144046262788374758) (lf 9003074034455920082956) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 100615582834835) (lf 878297596391964716) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639157) (lf 9298023790048298139676) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054145634376) (lf 9298239987019668127816) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16577880279) (lf 747680010105831446) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509813785) (lf 963875879145463872) (lf 6509813785) (lf 6509813785)) (node (lf 4362592303) (lf 9297978755151535980574) (lf 4362592303) (lf 4362592303)) (node (lf 794705) (lf 891797948303196180) (lf 794705) (lf 794705)) (node (lf 3350935) (lf 8560118009296671146032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3473755) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 94568200896536) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614661) (lf 9298167914032467279916) (lf 114912455614661) (lf 114912455614661)) (node (lf 1974505) (lf 8559964867118130970636) (lf 1974505) (lf 1974505))) (node (node (lf 10134659219) (lf 734173611149213724) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 6641539521041959993372) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 105565330604086) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695729) (lf 8781442890692871716878) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7896026205551489900678) (lf 1080958479508570156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1581241) (lf 117658213859356) (lf 1581241) (lf 1581241)) (node (lf 2056413) (lf 123159530176596) (lf 2056413) (lf 2056413)) (node (lf 16510681272) (lf 8707908120375079010326) (lf 16510681272) (lf 16510681272))) (node (node (lf 1351843) (lf 13690830915) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 7822338308443889827870) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1062940781927301158) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 8781695110963702595632) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440943) (lf 1062950675720011832) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 1080980469741125716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 614467) (lf 9298167906335885885470) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1130531062973005892) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 98966247473176) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 8855337970971087274030) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 7305703363693911605260) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86321931657349) (lf 1144000075715338268) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 9297933718055750565916) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 112163071557696) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 1062927585975828494) (lf 1990771) (lf 1990771))) (node (node (lf 1286299) (lf 819754099167117364) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 7895981169550786134046) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 698136016963354636) (lf 15101305045) (lf 15101305045)) (node (lf 70927023792239) (lf 7674737337554715590692) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1089541) (lf 3522875) (lf 8707908146763358076998) (lf 1089541)) (node (lf 1908913) (lf 6420169582758764707864) (lf 1908913) (lf 1908913)) (node (lf 117111478853765) (lf 7379517379178834346028) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 1099008061853302892) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907278172292) (lf 3408255) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583834161) (lf 9298023787849274884120) (lf 7583834161) (lf 7583834161)) (node (lf 130306960629957) (lf 9371954891426951331886) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 882782501369053196) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 17044108140563) (lf 954849988058832926) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925142) (lf 8855247889082935050268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108003719927611542) (lf 9298167925027583557696) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549845) (lf 8560181044298291658772) (lf 16980549845) (lf 16980549845))) (node (node (lf 86441664369572064459407374) (lf 1144014371850010678) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 9371729702649489375262) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 698139315632504846) (lf 8523603999) (lf 8523603999)) (node (lf 70927023743041) (lf 8560172046994641551398) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 1071984263253835880) (lf 13221798021)) (node (lf 59926403915789) (lf 7526983234382605828120) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 7822338316140471222316) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 639588121490604044) (lf 1908841) (lf 1908841))) (node (node (lf 122893) (lf 878307490654584856) (lf 122893) (lf 122893)) (node (lf 12282405043) (lf 138548666662936) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 123157382692916) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788341934) (lf 5534689832924518449166) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118208171548823) (lf 864785690951942188) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 7896107269240841109532) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549291054011318296) (lf 131955086458956) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 17114783927) (lf 792716006379618326) (lf 17114783927) (lf 17114783927))) (node (node (lf 237593) (lf 1008913531800387648) (lf 237593) (lf 237593)) (node (lf 4228309023) (lf 105563719991326) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 1062934734277804054) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408145) (lf 828759097049808944) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488486540) (lf 9297933715856727310360) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399367) (lf 98967723868206) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 6125057699778824273932) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 878297595318222876) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 86871887822876) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 8855337975369133785142) (lf 1744981) (lf 1744981)) (node (lf 70926084153393) (lf 828740405352136718) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 31337759301653) (lf 1144008874291871788) (lf 31337759301653) (lf 31337759301653)) (node (lf 499755) (lf 139648446742556) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 123159664394326) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 1062931984022339606) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 1144026463994478659) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9298077834343338311710) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 828759098861748272) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 1062946277673500720) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 8560181070686570725444) (lf 1335429)) (node (lf 15503646887) (lf 1144030862041055299) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 9372080983420424912926) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 107762542444612) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888523) (lf 3449251) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959783715651726) (lf 9371756720948718764056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 116559910174766) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 9076590794773249785868) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108257235077) (lf 783715955963707422) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307581975) (lf 7527055294175667142684) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839052823) (lf 9298077853035035983936) (lf 5839052823) (lf 5839052823)) (node (lf 16443662515) (lf 6493992585651732906004) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 12080144436) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 9371720695450234617886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 792718755963994124) (lf 14832804045) (lf 14832804045)) (node (lf 115457101795695841518534718) (lf 8707800041680603316260) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 1044943973791891526) (lf 2483200005)) (node (lf 11745468587) (lf 7379400274593406222360) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 105564659515436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 134149009473563) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828892453707908) (lf 3244417) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953460911) (lf 8855337958876459368472) (lf 12953460911) (lf 12953460911)) (node (lf 8117504253868195217548) (lf 7527136372163099492404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291503) (lf 8781541968785162420236) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 47830836371463) (lf 1080953531370700830) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558581) (lf 8264961085922410414108) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167513) (lf 8855355999663247949896) (lf 5839167513) (lf 5839167513)) (node (lf 16443416757) (lf 8707908119275567382548) (lf 16443416757) (lf 16443416757))) (node (node (lf 999903581552459926) (lf 918839882200670272) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058205) (lf 8264952079822667284510) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 882790748645785614) (lf 17114587351) (lf 17114587351)) (node (lf 70926889394241) (lf 891803994274971686) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764852231) (lf 3375445) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238059478307651596) (lf 8264852997332330070040) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 123156845821996) (lf 4899528773) (lf 4899528773)) (node (lf 1621353597059760200) (lf 7305577262904345001996) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 663567) (lf 10201096216) (lf 663567) (lf 663567)) (node (lf 16308953267) (lf 8265105198911463276568) (lf 16308953267) (lf 16308953267)) (node (lf 131955422757064) (lf 7896161325630509187124) (lf 131955422757064) (lf 131955422757064)) (node (lf 70926084202605) (lf 6789077437138304417806) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 118208171532435) (lf 918841537910636588) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 112160655638556) (lf 12416639129) (lf 12416639129)) (node (lf 761883) (lf 8265096220299510841420) (lf 761883) (lf 761883)) (node (lf 9372058511608756486326) (lf 7305793441184017317910) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6510092317) (lf 1135012670153392192) (lf 6510092317) (lf 6510092317)) (node (lf 8523341855) (lf 8855301933377975222302) (lf 8523341855) (lf 8523341855)) (node (lf 15101296848) (lf 936838887815544859) (lf 15101296848) (lf 15101296848)) (node (lf 3277079) (lf 882802292578353200) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646727) (lf 3260777) (lf 1646727) (lf 1646727)) (node (lf 26941189316623) (lf 7084333434206809341976) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012101) (lf 7379517380278345973806) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 8707601870102859120652) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190542357) (lf 864776894858919964) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 8855148809891132719132) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726246480931749908) (lf 123157516910646) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111225898279994892218925104) (lf 882783600880680974) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3825410071) (lf 819750800632234030) (lf 3825410071) (lf 3825410071)) (node (lf 516139) (lf 8265105201110486532124) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 131956428636256) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 747687706687225892) (lf 2072701) (lf 2072701))) (node (node (lf 10773348927598900822020) (lf 15033720928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8657575993) (lf 123155906297886) (lf 8657575993) (lf 8657575993)) (node (lf 1892515) (lf 936845489918836784) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 7305793459875714990136) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 936856483223175236) (lf 1335431)) (node (lf 1450151) (lf 1080987068958376032) (lf 1450151) (lf 1450151)) (node (lf 55531042086981) (lf 7822203208151649861676) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 108862054072390) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622125) (lf 7822239225953552613400) (lf 35737416622125) (lf 35737416622125)) (node (lf 112713566560397) (lf 138550143057966) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 8560117989505461846028) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136348821) (lf 878307491057238046) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669491) (lf 8264925057125391384604) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 123158187999296) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007157) (lf 7674638249566820237332) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663780156267462668) (lf 1135006073083625524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 7379481342685233922078) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 1044920335097200652) (lf 14832738461) (lf 14832738461)) (node (lf 1148555360443678910) (lf 936838891037130788) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1220741) (lf 3195205) (lf 8707908152260916215888) (lf 1220741)) (node (lf 15772016811) (lf 8264843990133075312664) (lf 15772016811) (lf 15772016811)) (node (lf 12027736542807803314182) (lf 9298023798844391161900) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 6051171644292049518604) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 878287699444989976) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686381) (lf 7896125281440327368728) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 8855301945472603127860) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058031) (lf 8781587004781436207116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517546408279848181778) (lf 1144003926154002462) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1405154423445291032) (lf 7822284264148849655836) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510256201) (lf 139651399532616) (lf 6510256201) (lf 6510256201)) (node (lf 13798732086116386258998) (lf 7674584207470803320854) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 253981) (lf 13087801408) (lf 253981) (lf 253981)) (node (lf 16980091037) (lf 7527091324072197799966) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 1130534357884059662) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 1098969577134391334) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3277145) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 6715389545532692463640) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 8265096202707324796972) (lf 7047028807) (lf 7047028807)) (node (lf 1908967) (lf 666609719254876172) (lf 1908967) (lf 1908967))) (node (node (lf 5436219405) (lf 954870333587488792) (lf 5436219405) (lf 5436219405)) (node (lf 31339638579221) (lf 9372026936926361485336) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 9371954894725486215220) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 738668412804562958) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6715326495144419672198) (lf 963864884029186092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 8855355975473992138780) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608356753915930) (lf 8855446073854818779212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443580601) (lf 8560181045397803286550) (lf 16443580601) (lf 16443580601))) (node (node (lf 794689) (lf 13422362691) (lf 794689) (lf 794689)) (node (lf 17114341567) (lf 8855337962174994251806) (lf 17114341567) (lf 17114341567)) (node (lf 827427) (lf 1062939682415673380) (lf 827427) (lf 827427)) (node (lf 3490077) (lf 891809491833110576) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646745) (lf 3285391) (lf 1646745) (lf 1646745)) (node (lf 91276186993368266130636814) (lf 8264925054926368129048) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 9371765740242601426990) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 7231871351402665394188) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 83418980840616371656237074) (lf 10940022812) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857885867424759956) (lf 6641602571436743295004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 8265096208204882935862) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507191877809) (lf 8560226076996030562318) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 466969) (lf 11677491246) (lf 466969) (lf 466969)) (node (lf 1548467) (lf 9298167905236374257692) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 139654083887216) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 9002803831672416895012) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12148056197) (lf 16107044931) (lf 12148056197) (lf 12148056197)) (node (lf 869299194305118384) (lf 8265096195010743402526) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990851) (lf 1071953478740197424) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 7674737348549831868472) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3506477) (lf 936849886153408568) (lf 155653)) (node (lf 10846928735012479320070) (lf 17046683715) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115490054320) (lf 9298122870339612098590) (lf 106115490054320) (lf 106115490054320)) (node (lf 7852597349) (lf 891820488761327684) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3195253) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 7084360455804573614104) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162573) (lf 9371810776238875213870) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 747674512547692556) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117108257235091) (lf 1080953531236483100) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 7895981168451274506268) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 109964048269376) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1085498367919587504) (lf 8781695092272004923406) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 101165338640532) (lf 1135002774548742190) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564843) (lf 7527046288075924013086) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 9298240000213807661152) (lf 8389369933) (lf 8389369933)) (node (lf 1139548160517701820) (lf 7674728330355460833316) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335443) (lf 3391803) (lf 1098986069808808004) (lf 1335443)) (node (lf 1515685) (lf 1144052854756982908) (lf 1515685) (lf 1515685)) (node (lf 117111747322053) (lf 7527082324569524437036) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1062977065811017832) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703087) (lf 7896071238244798824472) (lf 7583703087) (lf 7583703087)) (node (lf 130306960662733) (lf 8855401021365870575662) (lf 130306960662733) (lf 130306960662733)) (node (lf 9298240007368016167084) (lf 8560172032700990390284) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230220957683957892) (lf 918841536971112478) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 98966515908636) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951430) (lf 8265105220901695832128) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662549) (lf 7305793440084505690132) (lf 16443662549) (lf 16443662549))) (node (node (lf 8117414155484147122316) (lf 12214362166) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 8264925058224903012382) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 1107970729880502284) (lf 6510338079) (lf 6510338079)) (node (lf 70927023841377) (lf 792724802472640550) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 1098992666878574672) (lf 13221601413)) (node (lf 26941055082509) (lf 6420178589958019465240) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044231) (lf 8265042159511796252716) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 7674485122781442850828) (lf 16577781927) (lf 16577781927))) (node (node (lf 95668115988618) (lf 819738699561877528) (lf 95668115988618) (lf 95668115988618)) (node (lf 3691421747) (lf 117657945423896) (lf 3691421747) (lf 3691421747)) (node (lf 7583965257) (lf 8855337974269622157364) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762366017710) (lf 1062926486464200716) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118207768879251) (lf 810742501865848876) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974297) (lf 9371810766343270563868) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054145634328) (lf 9372026963314640552008) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16577880247) (lf 6789194535126662774806) (lf 16577880247) (lf 16577880247))) (node (node (lf 532511) (lf 963877535526600768) (lf 532511) (lf 532511)) (node (lf 4362592287) (lf 9371765731446508404766) (lf 4362592287) (lf 4362592287)) (node (lf 1056865) (lf 1062934734143586324) (lf 1056865) (lf 1056865)) (node (lf 3482023) (lf 8707691961886615994416) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 11208351879) (lf 11208351879)) (node (lf 6936768500368374268044) (lf 7822194189957278826520) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 9371954890327439704108) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 8707538819708075819020) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013707411) (lf 878288799225069596) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 6715326497336932417564) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 8265006136212335362102) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186193) (lf 7674674275065304383502) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7896026205551422750854) (lf 1080971124496269356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526425) (lf 123155772080156) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 131955623329876) (lf 1810587) (lf 1810587)) (node (lf 16376463544) (lf 9076843001849941131286) (lf 16376463544) (lf 16376463544))) (node (node (lf 1368227) (lf 954875276826345539) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 7896125284738862252062) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1071947981182058534) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 1044931879163985968) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 1071957874974769208) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1080980466318344259) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 9371954882630858309662) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1062957274601717828) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3277175) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 7822230218754297856024) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 112161863598126) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 7674638245168773726220) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339658901) (lf 1144021518205829148) (lf 99516339658901) (lf 99516339658901)) (node (lf 30239992635415) (lf 9371720694350722990108) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151127) (lf 7822338327135587500096) (lf 5839151127) (lf 5839151127)) (node (lf 7986913395) (lf 1071934785230585870) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302683) (lf 864790088998453300) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 8264916051025648255006) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 698139315498287116) (lf 15101305037) (lf 15101305037)) (node (lf 115457138711704186634747966) (lf 8560181053094384680996) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 8781695123058330501190) (lf 1409392645)) (node (lf 1908921) (lf 6641530511643681980440) (lf 1908921) (lf 1908921)) (node (lf 117111747289221) (lf 8264961094718503436332) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 138004548026476) (lf 7047274535) (lf 7047274535))) (node (node (lf 918820095354028164) (lf 3473791) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11879702701) (lf 9371810764144247308312) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 7379517383576880857140) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007367613317292) (lf 7674737324360576057356) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 30238650343447) (lf 963857187447791646) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 9297969746852769595420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553853078) (lf 9371954901322555981888) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549813) (lf 891794098670321684) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218043535) (lf 900825489529700416) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559197) (lf 7084360459103108497438) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 738675560569667598) (lf 15101321431) (lf 15101321431)) (node (lf 70927023611969) (lf 882796795020214310) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3391821) (lf 1071986462277091436) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 86871619387416) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 7896125292435443646508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040712) (lf 5534689831825006821388) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3288457229) (lf 900809545872900120) (lf 3288457229) (lf 3288457229)) (node (lf 12148170899) (lf 139648178307096) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 131953475846196) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144045712696983726) (lf 6789068429939049660430) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615582834823) (lf 878307491996762156) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 8265042150715703230492) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 138552156323916) (lf 778333) (lf 778333)) (node (lf 16577781975) (lf 7674674279463350894614) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509797401) (lf 1080969474624847936) (lf 6509797401) (lf 6509797401)) (node (lf 8523341879) (lf 7822284265248361283614) (lf 8523341879) (lf 8523341879)) (node (lf 15101313244) (lf 137998776664086) (lf 15101313244) (lf 15101313244)) (node (lf 3195157) (lf 7305793455477668479024) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 9371720692151699734552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012103) (lf 8264952088618760306734) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 7305649320498383061004) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 810737553593761820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 7822131141761518780444) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852433477) (lf 9298059833138968330294) (lf 7852433477) (lf 7852433477)) (node (lf 111225898279995991999184944) (lf 7305793436785970806798) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1677910037) (lf 1144008871808360492) (lf 1677910037) (lf 1677910037)) (node (lf 499739) (lf 7896161312436369653788) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 131955757547606) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 1098960781041369110) (lf 2089211) (lf 2089211))) (node (node (lf 10773132750418740527108) (lf 14228414548) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8657575999) (lf 9371864810638310735902) (lf 8657575999) (lf 8657575999)) (node (lf 1925351) (lf 828759096714264624) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 1071953476928258096) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 8707755023276515573828) (lf 1597573)) (node (lf 127005875364007) (lf 1080981565829988419) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 7379481350381815316524) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1044943975603830854) (lf 15906709733) (lf 15906709733))) (node (node (lf 3020136461) (lf 3187075) (lf 3020136461) (lf 3020136461)) (node (lf 8781505959783715618958) (lf 7084369463003828371480) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 117659421818926) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091597) (lf 792710508821479436) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136316053) (lf 810734798842003486) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 95667980976156) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667543) (lf 9371864829330008408128) (lf 7986667543) (lf 7986667543)) (node (lf 16577880275) (lf 7674584206371291693076) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946329101) (lf 954870335466537012) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 6641611579735509680158) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 882790748511567884) (lf 16980353237) (lf 16980353237)) (node (lf 140204310388959) (lf 8781587017975575740452) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 1062958372301406278) (lf 4630683653)) (node (lf 11611234443) (lf 7526974227183351070744) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 7896071249239915102252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 138005084897396) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3277185) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 9298059816646293913624) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 105565196386356) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735787) (lf 891789700623810572) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447049751) (lf 1080971123556745246) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 7379562406379015110684) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510272585) (lf 123158724870216) (lf 6510272585) (lf 6510272585)) (node (lf 9298262528114529304756) (lf 1044916486001197076) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 999903581552459918) (lf 918841539252813888) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091061) (lf 8855247890182446678046) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 1062934733740933134) (lf 14967038111) (lf 14967038111)) (node (lf 70926084087873) (lf 936839990548758566) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2617434119) (lf 3424597) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 8855148807692109463576) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 131952938975276) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551800392) (lf 7674512144379207122956) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 5436219407) (lf 13087473688) (lf 5436219407) (lf 5436219407)) (node (lf 8929043885775664726162) (lf 8855446045267516456984) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131956429430988) (lf 8265105214304626065460) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856946225) (lf 8781325797102559870990) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985488007) (lf 11544059948) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526453) (lf 7822338307344378200092) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 8265105227498765598796) (lf 778315) (lf 778315)) (node (lf 16577896681) (lf 8560172038198548529174) (lf 16577896681) (lf 16577896681))) (node (node (lf 532505) (lf 1144019869408149568) (lf 532505) (lf 532505)) (node (lf 12953575607) (lf 9298023791147809767454) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 936838892849070116) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 8560181059691454447664) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1253509) (lf 3309929) (lf 1253509) (lf 1253509)) (node (lf 61026184060967) (lf 7527055291976643887128) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638077641) (lf 100067235512366) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023324234301610) (lf 738667313292935180) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801155093) (lf 878307490923020316) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 9297870667660967264284) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 131953610063926) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107241) (lf 8560181040999756775438) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825410069) (lf 864786796906020910) (lf 3825410069) (lf 3825410069)) (node (lf 417835) (lf 8855401011470265925660) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 138553498501216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889558125) (lf 6789194542823244169252) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12148121765) (lf 15033172035) (lf 12148121765) (lf 12148121765)) (node (lf 8657575985) (lf 131951999451166) (lf 8657575985) (lf 8657575985)) (node (lf 1990891) (lf 1044931880975925296) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 8560172056890246201400) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 8707908145663846449220) (lf 1597575)) (node (lf 1515687) (lf 1135030262339436640) (lf 1515687) (lf 1515687)) (node (lf 46734412128261) (lf 7895990184446622285868) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 138001997889606) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049483) (lf 3416479) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719405) (lf 8264961083723387158552) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871693) (lf 139649654702126) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 8707691942095406694412) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6641530511650192507012) (lf 900809546275553310) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 9371729701549977747484) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 131954281152576) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 8707655917696434176020) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 846763051944411276) (lf 1144013272338382900) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 7527055295275178770462) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 1062926485121359884) (lf 16980353181) (lf 16980353181)) (node (lf 1148555360443547838) (lf 1062939680603734052) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1351813) (lf 3260741) (lf 9003056057440805912656) (lf 1351813)) (node (lf 8633859947400709554314) (lf 8855139800492854706200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 9371810775139363586092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 6124958620587021942796) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911367) (lf 734173610880778264) (lf 96217938911367) (lf 96217938911367)) (node (lf 132504104607917) (lf 8265060162915189489688) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 9298023803242437673012) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 9076734909961325903884) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84023517546404981246148614) (lf 1144001175226966046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405158271937331224) (lf 7896071240443822080028) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510256153) (lf 8855392028460266979400) (lf 6510256153) (lf 6510256153)) (node (lf 13798700558169410289718) (lf 738672810851074070) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 4362330141) (lf 954868685058244672) (lf 4362330141) (lf 4362330141)) (node (lf 9298023808193998979228) (lf 100066161770526) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 794719) (lf 137998239793166) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 7231952435987167510576) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 3342681) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 7084324427007554584600) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 8265105209906579554348) (lf 5436416069) (lf 5436416069)) (node (lf 16175145189) (lf 6493929530858903093260) (lf 16175145189) (lf 16175145189))) (node (node (lf 1225023082331226124) (lf 963853888912908312) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 64325255864371) (lf 9372080980121890029592) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430150867) (lf 9298239976024551850036) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202545) (lf 8707610878401625505806) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7895918115861830975622) (lf 963877534184423468) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515701) (lf 9298077833243826683932) (lf 1515701) (lf 1515701)) (node (lf 1827037) (lf 9298167931624653324364) (lf 1827037) (lf 1827037)) (node (lf 16510779624) (lf 891795198181949462) (lf 16510779624) (lf 16510779624))) (node (node (lf 10625756967207314882584) (lf 13423370312) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 12819292335) (lf 9298059819944828796958) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 1071946881670430756) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 8707800048277673082928) (lf 3522845) (lf 3522845)))) (node (node (node (lf 109961364422788) (lf 3375473) (lf 109961364422788) (lf 109961364422788)) (node (lf 91277957943850287122169894) (lf 8855220865286147522584) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 105564793733166) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 7305658327697637818380) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83418980840614172431630340) (lf 10469531676) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 7084324429206577840156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 8855446061760190873654) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 8707800029585975410702) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893333) (lf 13087653934) (lf 10268893333) (lf 10268893333)) (node (lf 1548459) (lf 9298239962830412316700) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 139654889193596) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 792723702961012772) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15369412773) (lf 16107724912) (lf 15369412773) (lf 15369412773)) (node (lf 869299194305118384) (lf 8855392005370522796062) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 1107982275759226928) (lf 1990819) (lf 1990819)) (node (lf 3375405) (lf 8560181064089500958776) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155655) (lf 3359023) (lf 8707908139066776682552) (lf 155655)) (node (lf 10847144912193109418018) (lf 963886874261880899) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 565315) (lf 9371909846634584522782) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 936856485035114564) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 7379508360984463310872) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551661581) (lf 109962840309806) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 6789194529629104635916) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626131) (lf 1080971123422527516) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 8264916049926136627228) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 7822320312737077985344) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1085498367650955440) (lf 1044913187466313742) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 237595) (lf 1135014320159031342) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 94568603549726) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 9372026976508780085344) (lf 6241755165) (lf 6241755165)) (node (lf 9335178535360133824700) (lf 8560172045895129923620) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3473723) (lf 8560226107782356140102) (lf 1597587)) (node (lf 1908901) (lf 5829873772398985314328) (lf 1908901) (lf 1908901)) (node (lf 125907840344261) (lf 8264952087519248678956) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 1071986464089030764) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835717) (lf 3359103) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 8265006119719660945432) (lf 4362477613) (lf 4362477613)) (node (lf 121510062301325) (lf 8855446057362144362542) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855504637150434525356) (lf 8707745985290935238668) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230220957885309060) (lf 10940039198) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7010591510958326464662) (lf 7896017197248293535772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 8855401031261475225664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662517) (lf 8560172037099036901396) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302559) (lf 1080963977066709046) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 8855220868584682405918) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 85221547442188) (lf 8523604055) (lf 8523604055)) (node (lf 70927023841345) (lf 828753599491670054) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 8781713156148537688168) (lf 11074183301)) (node (lf 59926672416805) (lf 6641539518842936737816) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789314) (lf 8855337969871575646252) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 8559928838321111941132) (lf 15503777959) (lf 15503777959))) (node (node (lf 95668115988614) (lf 864780748853870616) (lf 95668115988614) (lf 95668115988614)) (node (lf 3557187603) (lf 123155503644696) (lf 3557187603) (lf 3557187603)) (node (lf 7584096337) (lf 7822338320538517733428) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796782) (lf 1071933685718958092) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 87421443301511) (lf 810742495423397932) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 7527172387765978988572) (lf 12416639157) (lf 12416639157)) (node (lf 1549285556453179416) (lf 116561923440716) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 17114783975) (lf 7305703369191469744150) (lf 17114783975) (lf 17114783975))) (node (node (lf 794655) (lf 1008911876090232867) (lf 794655) (lf 794655)) (node (lf 8523358271) (lf 7379562407478526738462) (lf 8523358271) (lf 8523358271)) (node (lf 8657838161) (lf 1071941933398343700) (lf 8657838161) (lf 8657838161)) (node (lf 3514795) (lf 9002839867066505691184) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488486564) (lf 8264916047727113371672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 9298239971626505338924) (lf 13490512069) (lf 13490512069)) (node (lf 1908937) (lf 8781325796003048243212) (lf 1908937) (lf 1908937))) (node (node (lf 14161191059) (lf 774708756574732316) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 7084261378811794538524) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309182611) (lf 9371810780636921724982) (lf 16309182611) (lf 16309182611)) (node (lf 70926084186161) (lf 8707691943194918322190) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1253401) (lf 1135001675037114412) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 131951865233436) (lf 1515673) (lf 1515673)) (node (lf 1827027) (lf 138552693194836) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 1044917585512824854) (lf 1024123) (lf 1024123))) (node (node (lf 1400995) (lf 1008918479804039244) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 8265060166213724373022) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 137999850405926) (lf 1990885) (lf 1990885)) (node (lf 3244321) (lf 8781713125362212110384) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 1098979472739041336) (lf 1138821)) (node (lf 12282355879) (lf 1135023665269669972) (lf 12282355879) (lf 12282355879)) (node (lf 1614019) (lf 9298239963929923944478) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1071964473856475204) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3309943) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 8264952076524132401176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 7896125293534955274286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 8560081960708442816524) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525703317) (lf 774708756708950046) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633258023) (lf 6641611578635998052380) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376054807) (lf 8265060184905422045248) (lf 6376054807) (lf 6376054807)) (node (lf 16577896691) (lf 6493929535256949604372) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 918833290969448500) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 8855211861385427648542) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 738675560435449868) (lf 16980386013) (lf 16980386013)) (node (lf 115457138711704186634616894) (lf 891802894763343908) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 9003056051943247773766) (lf 2483134469)) (node (lf 1044936280432230564) (lf 6715317487938654404632) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670172896167502018) (lf 7379562415175108132908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927751) (lf 130850474541083) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828891447050372) (lf 3506559) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751783085) (lf 109961363914776) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886822541) (lf 8264961099116549947444) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 8560181039900245147660) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 1008895937332641822) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 7379517370382741323804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 9298239982621621616704) (lf 6510272597) (lf 6510272597)) (node (lf 16443547861) (lf 8707800032884510294036) (lf 16443547861) (lf 16443547861))) (node (node (lf 855771350710796430) (lf 900825483422752832) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980123837) (lf 7527082316872943042590) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 747682759824424974) (lf 17114603743) (lf 17114603743)) (node (lf 70926889525345) (lf 7674737338654227218470) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 7822131139562495524888) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575395639430) (lf 8265060173910305767468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621357445551800420) (lf 6493920523659648335884) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5435940877) (lf 918817891968114712) (lf 5435940877) (lf 5435940877)) (node (lf 16308936883) (lf 8855392002071987912728) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353737) (lf 138550545711156) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 8781316789903305113614) (lf 1974385) (lf 1974385))) (node (node (lf 118207768879239) (lf 900814494413422636) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639129) (lf 8855337961075482624028) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 139651667968076) (lf 761931) (lf 761931)) (node (lf 16577781943) (lf 8781478923887937257494) (lf 16577781943) (lf 16577781943))) (node (node (lf 532509) (lf 1080969471201927232) (lf 532509) (lf 532509)) (node (lf 4228243487) (lf 7896071241543333707806) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 792723704772952100) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277077) (lf 8560172052492199690288) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3211625) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488437388) (lf 6641611576436974796824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 9371756733043346669614) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 7674584201973245181964) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 819744752848519196) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 7895918118056491204636) (lf 134702322573461) (lf 134702322573461)) (node (lf 5704818709) (lf 7896125297933001785398) (lf 5704818709) (lf 5704818709)) (node (lf 111225898279995991998988336) (lf 7674728318260832927758) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3825410071) (lf 1144021519279570988) (lf 3825410071) (lf 3825410071)) (node (lf 1007677) (lf 8265096193911231774748) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 138552827412566) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 1107967980296126486) (lf 2056435) (lf 2056435))) (node (node (lf 10773348927599370608674) (lf 14227767363) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362543153) (lf 116558836432926) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 882802294390292528) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 1098975074692530224) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3473717) (lf 891820486949388356) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1144031961552699459) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 7527055302971760164908) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1130531063107223622) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167620109) (lf 3219847) (lf 5167620109) (lf 5167620109)) (node (lf 8781505959233624260750) (lf 7527091320773662916632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 123156980039726) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 7305739392490930634764) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516339626117) (lf 864780749256523806) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 7822203199355556839452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 116561118134336) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 738671711339446292) (lf 16577880243) (lf 16577880243))) (node (node (lf 4093878293) (lf 963869282075697204) (lf 4093878293) (lf 4093878293)) (node (lf 4362575925) (lf 6715398556030482104350) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 891797947766325260) (lf 14832803997) (lf 14832803997)) (node (lf 140204310388927) (lf 9002947946860493013028) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 1071965571556163654) (lf 4630814725)) (node (lf 15772000427) (lf 85772107743256) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 8265006130714777223212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 5460875833932270125068) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154239495) (lf 109962102112323) (lf 3154239495) (lf 3154239495)) (node (lf 132504104607919) (lf 112160387203096) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854107422429315212) (lf 7822284277342989189172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 8560226075896518934540) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84022336846697872777953286) (lf 1134996726899245086) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953558553) (lf 7527136358968959959068) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272537) (lf 131954818023496) (lf 6510272537) (lf 6510272537)) (node (lf 2023543) (lf 1062930884510711828) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 12886237248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 9297969747952281223198) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 1071934784021946382) (lf 17114587295) (lf 17114587295)) (node (lf 14167680482237615964224) (lf 8707908129171172032550) (lf 14167680482237615964224) (lf 14167680482237615964224)))) (node (node (node (lf 4764917767) (lf 3178841) (lf 4764917767) (lf 4764917767)) (node (lf 97318390292621) (lf 9297870665461944008728) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416071) (lf 138550008840236) (lf 5436416071) (lf 5436416071)) (node (lf 1621357445551784008) (lf 8559955859918876213260) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 401421) (lf 954852741401444376) (lf 401421) (lf 401421)) (node (lf 1482805) (lf 9298167903037351002136) (lf 1482805) (lf 1482805)) (node (lf 131956429430984) (lf 8855446060660679245876) (lf 131956429430984) (lf 131956429430984)) (node (lf 70926084202601) (lf 675618018021261326) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118208171532423) (lf 13087637548) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 7896125283639350624284) (lf 106115288703129) (lf 106115288703129)) (node (lf 778267) (lf 8855401037858544992332) (lf 778267) (lf 778267)) (node (lf 16577896633) (lf 882787998927192086) (lf 16577896633) (lf 16577896633))) (node (node (lf 794649) (lf 1144019866924638272) (lf 794649) (lf 794649)) (node (lf 12953575599) (lf 9371810767442782191646) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 936838890701586468) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 8781541988576371720240) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13490135173) (lf 3342697) (lf 13490135173) (lf 13490135173)) (node (lf 61026184060943) (lf 95667712540696) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747652) (lf 7822239238048180518958) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 6494001588452941152268) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 900809546141335580) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 9371657643955939688476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 138550679928886) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107217) (lf 8781541969884674048014) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 204821) (lf 918841538044854318) (lf 204821) (lf 204821)) (node (lf 94905178124558540946620442) (lf 9371909845535072895004) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 139653010145376) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 7674638258362913259556) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11611185285) (lf 15033983072) (lf 11611185285) (lf 11611185285)) (node (lf 96718788228421268288241712) (lf 138549069316126) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925315) (lf 1062946279485440048) (lf 1925315) (lf 1925315)) (node (lf 3260711) (lf 8781532985775163473976) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204363) (lf 3211577) (lf 9076843027138708570180) (lf 1204363)) (node (lf 1908903) (lf 1135030264486920288) (lf 1908903) (lf 1908903)) (node (lf 97926681079912863791333380) (lf 8264925065921484406828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1062963871671484496) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093899) (lf 3441021) (lf 112710479093899) (lf 112710479093899)) (node (lf 62125695688749) (lf 9297978751853001097240) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510062301381) (lf 8265096203806836424750) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307497500845) (lf 828739305840508940) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822122132367603810436) (lf 900806791725080606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 6715425576528734748700) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 138551351017536) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724936101522781798484) (lf 9002803822876323872788) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 990878240020267148) (lf 1144013269854871604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 95668115193886) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1062934733606715404) (lf 1826911) (lf 1826911)) (node (lf 1148555359906676926) (lf 1098968477622763556) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1613957) (lf 3293509) (lf 9003074071839315427408) (lf 1613957)) (node (lf 1417261) (lf 9297861658262689251352) (lf 1417261) (lf 1417261)) (node (lf 12027736550504384708614) (lf 7527172396562072010796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 6493893502061884063756) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206178758790) (lf 711652308504789016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16174817457) (lf 8855355973274968883224) (lf 16174817457) (lf 16174817457)) (node (lf 6510223437) (lf 9371810779537410097204) (lf 6510223437) (lf 6510223437)) (node (lf 140203773485231) (lf 936825696897597452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84023517546408279848181766) (lf 1144021518340046878) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1405158271937314840) (lf 8265006121918684200988) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 5704851481) (lf 8855446071655795523656) (lf 5704851481) (lf 5704851481)) (node (lf 13798732086115580952630) (lf 6494001593950499291158) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 6509813789) (lf 954868679756505152) (lf 6509813789) (lf 6509813789)) (node (lf 1564735) (lf 8264961087021922041886) (lf 1564735) (lf 1564735)) (node (lf 8657838173) (lf 792714901499109396) (lf 8657838173) (lf 8657838173)) (node (lf 3285391) (lf 7305739412282139934768) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 7379472332187444281368) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028805) (lf 8855401020266358947884) (lf 7047028805) (lf 7047028805)) (node (lf 1908965) (lf 6789077436038792790028) (lf 1908965) (lf 1908965))) (node (node (lf 1204243) (lf 1008895936929988632) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 6346391615862070296604) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 9372026952319524274228) (lf 16309199059) (lf 16309199059)) (node (lf 70926084186217) (lf 747675612059320334) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7896026205551489900690) (lf 1008900885470511148) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416622745) (lf 9371864809538799108124) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 9371954907919625748556) (lf 1810643) (lf 1810643)) (node (lf 16510779576) (lf 8560226081394077073430) (lf 16510779576) (lf 16510779576))) (node (node (lf 303139) (lf 954873077803057219) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 9371846796239801221150) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 137999716188196) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 936845488106897456) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 9297942723055982067736) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 7896071250339426730030) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 7674593209172499939340) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83418980840616371656237060) (lf 963877533110681628) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857884217955877012) (lf 7379472334386467536924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 9298167919530025418806) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 8781587005880947834894) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715094462613) (lf 1008901984982138926) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 6420241643651337650206) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 8855446079352376918102) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703836) (lf 7674674287159932289060) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99517413499013) (lf 16912769148) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 9298113863140357341214) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 96765613572123) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 891813889879621688) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548871) (lf 3408175) (lf 1044936277210497080) (lf 548871)) (node (lf 10847144907794593103878) (lf 963886881576763476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 581699) (lf 8855446048566051340318) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1044942876092203076) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3162487) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 7527082313574408159256) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 7896107279136445759534) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 7231916387398939181068) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108525670547) (lf 1134996726765027356) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 8855211860285916020764) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 8265042170506912530496) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1085497268139327664) (lf 8781713106670514438158) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 253979) (lf 1144009973803499566) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 7822194193255813709854) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 9372081019704308629600) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 882795695508586532) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 936857582734803014) (lf 7158066364012550996100)) (node (lf 1515697) (lf 6346382606463792283672) (lf 1515697) (lf 1515697)) (node (lf 125908377215173) (lf 9297969755648862617644) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 1130534364192292972) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703085) (lf 8855301930079440338968) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323533) (lf 9298167915131978907694) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368015970476) (lf 8781532961585907662860) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237015) (lf 10603749406) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 8264952078723155656732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 8855446067257749012544) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 882786899415564308) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080563215) (lf 1135007172595253302) (lf 2080563215) (lf 2080563215)) (node (lf 12953559221) (lf 9297942726354516951070) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 137998105575436) (lf 6376054815) (lf 6376054815)) (node (lf 70927023743073) (lf 7305793449980110340134) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 1062977063999078504) (lf 13221666949)) (node (lf 59926672416781) (lf 7084261376612771282968) (lf 59926672416781) (lf 59926672416781)) (node (lf 963880284776317062) (lf 9371846803936382615596) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266164902) (lf 8707502790911056789516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206178758790) (lf 864774695835664408) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7717953587) (lf 131951596797976) (lf 7717953587) (lf 7717953587)) (node (lf 123709085556937) (lf 7896125296833490157620) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374702) (lf 1098955283483230220) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 100615985504407) (lf 864785697394393132) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526455) (lf 109961632350236) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054145536024) (lf 123158993305676) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 17114783959) (lf 9076590800270807924758) (lf 17114783959) (lf 17114783959))) (node (node (lf 6510092319) (lf 1008911880586788928) (lf 6510092319) (lf 6510092319)) (node (lf 4228309039) (lf 7527136360068471586846) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095056) (lf 792718756635082774) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 9076626843361478115376) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 8707655931444491223180) (lf 8855211858086892765208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035271) (lf 9372026947921477763116) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 675616918509633548) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 878296495806578716) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 7526983236581629083676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 7822320307239519846454) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722499121) (lf 8781478919489890746382) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677910037) (lf 1135014320024813612) (lf 1677910037) (lf 1677910037)) (node (lf 516157) (lf 138548935098396) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 139652204838996) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 8781713111068560949270) (lf 1040507) (lf 1040507))) (node (node (lf 1466531) (lf 1080976073842098252) (lf 1466531) (lf 1466531)) (node (lf 9371810785588483047582) (lf 8855355976573503766558) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876163) (lf 828759092217905179) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 9003074054247129382960) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 7674737355146901635140) (lf 1204357)) (node (lf 15503581351) (lf 1144030864524427348) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 9372026940224896368670) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 107760730013723) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3342711) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 8855247886883911794712) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 8265060175009817395246) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 8707655913298387664908) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516071190661) (lf 774706001822973982) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633258007) (lf 7084333436405832597532) (lf 65424633258007) (lf 65424633258007)) (node (lf 7986667591) (lf 8855355995265201438784) (lf 7986667591) (lf 7986667591)) (node (lf 16443662547) (lf 675621316556144660) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 12080930868) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 9297933719155262193694) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 747682759690207244) (lf 15101304989) (lf 15101304989)) (node (lf 115457138711704186097745982) (lf 8560226089090658467876) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 9076843028238220197958) (lf 4630618117)) (node (lf 3154485291) (lf 7084252369413516525592) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 7527136367765052981292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 138004682244206) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828892453707914) (lf 3539327) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132503030849709) (lf 7822320290746845429784) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132676) (lf 7379562419573154644020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 8707754992490189996044) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832447000599) (lf 1008913529518686238) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 100066027552796) (lf 1515577) (lf 1515577)) (node (lf 5839167561) (lf 9372081002112122585152) (lf 5839167561) (lf 5839167561)) (node (lf 16443547829) (lf 936830094944108564) (lf 16443547829) (lf 16443547829))) (node (node (lf 999886538786652302) (lf 918839888039215168) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058221) (lf 98966650126366) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 792718756098211854) (lf 15101321375) (lf 15101321375)) (node (lf 70926889525313) (lf 8560181054193896308774) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 2617368583) (lf 2617368583)) (node (lf 90673421184014633310388236) (lf 7895918115857467949080) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 9371864818334892130348) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 6789068428839538032652) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 401423) (lf 10939990040) (lf 401423) (lf 401423)) (node (lf 12282388627) (lf 9371900836136794882072) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 139650057355316) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856946281) (lf 6493929531958414721038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488019) (lf 918828892922937388) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515703) (lf 9298059818845317169180) (lf 1515703) (lf 1515703)) (node (lf 1007709) (lf 7896161338824648720460) (lf 1007709) (lf 1007709)) (node (lf 16577650871) (lf 828744803398647830) (lf 16577650871) (lf 16577650871))) (node (node (lf 794653) (lf 1080971125838446656) (lf 794653) (lf 794653)) (node (lf 8523341871) (lf 8265006123018195828766) (lf 8523341871) (lf 8523341871)) (node (lf 15101313232) (lf 882795697320525860) (lf 15101313232) (lf 15101313232)) (node (lf 3162391) (lf 8781532981377116962864) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13490135175) (lf 3228009) (lf 13490135175) (lf 13490135175)) (node (lf 1433647) (lf 6715398552731947221016) (lf 1433647) (lf 1433647)) (node (lf 14027399365) (lf 7084369475098456277038) (lf 14027399365) (lf 14027399365)) (node (lf 16040943819) (lf 8560027917512914272268) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004497941) (lf 864780749122306076) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 8264852999531353325596) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852433429) (lf 8265060179407863906358) (lf 7852433429) (lf 7852433429)) (node (lf 111225898279995991730552880) (lf 8560172033800502018062) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 204823) (lf 810743601377476654) (lf 204823) (lf 204823)) (node (lf 516147) (lf 8855392004271011168284) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 139652339056726) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 7674593222366639472676) (lf 2056427) (lf 2056427))) (node (node (lf 10773348923200854310916) (lf 14362001475) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 70922862534705) (lf 117658348077086) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892547) (lf 891809493645049904) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 1107982273947287600) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 8560226106682844512324) (lf 1204359)) (node (lf 1368229) (lf 1080987066810892384) (lf 1368229) (lf 1368229)) (node (lf 46734412161093) (lf 95669054717996) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1062958374113345606) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167751181) (lf 3375485) (lf 5167751181) (lf 5167751181)) (node (lf 1450033) (lf 100065759117336) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 131953073193006) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 7674674273965792755724) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108525670533) (lf 864777994370547742) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 7895990175650529263644) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 117660629778496) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 6789194534027151147028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6241361941) (lf 1080962877555081268) (lf 6241361941) (lf 6241361941)) (node (lf 4362575917) (lf 7084333437505344225310) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 936833944040112140) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678942) (lf 9076734923155465437220) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1155205) (lf 3178821) (lf 1098987169320435782) (lf 1155205)) (node (lf 11745452171) (lf 7822122132363240767512) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 8855301941074556616748) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 5534662810227242549260) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154370575) (lf 734172511369134104) (lf 3154370575) (lf 3154370575)) (node (lf 12953460909) (lf 7822338305145354944536) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 8265006135112823734324) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 8707800028486463782924) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517438318590189256710) (lf 1134993975838007326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953542169) (lf 105563585773596) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839069209) (lf 138551887888456) (lf 5839069209) (lf 5839069209)) (node (lf 69826975031351) (lf 1071938083765469204) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080612377) (lf 12885450816) (lf 2080612377) (lf 2080612377)) (node (lf 16980091053) (lf 9371756724247253647390) (lf 16980091053) (lf 16980091053)) (node (lf 1144037465621446814) (lf 1071941932995690510) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 14167680481138104336448) (lf 1062940780115361830) (lf 14167680481138104336448) (lf 14167680481138104336448)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125901) (lf 9371657641756916432920) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874311) (lf 139649520484396) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145191) (lf 8707529812508821061644) (lf 16175145191) (lf 16175145191))) (node (node (lf 663565) (lf 954846689523949592) (lf 663565) (lf 663565)) (node (lf 31339638579237) (lf 9298239960631389061144) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069898653896) (lf 9298167918430513791028) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913489) (lf 7674584203072756809742) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782210711) (lf 954857684640227372) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 8265060165114212745244) (lf 12953526453) (lf 12953526453)) (node (lf 614427) (lf 9371909871923351961676) (lf 614427) (lf 614427)) (node (lf 16577798329) (lf 7674737329858134196246) (lf 16577798329) (lf 16577798329))) (node (node (lf 6510092313) (lf 13423108168) (lf 6510092313) (lf 6510092313)) (node (lf 12953575583) (lf 109961766567966) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 1130517866685792292) (lf 827459) (lf 827459)) (node (lf 3473693) (lf 9076689893756261417008) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1646725) (lf 3244397) (lf 1646725) (lf 1646725)) (node (lf 61026049777679) (lf 7822203197156533583896) (lf 61026049777679) (lf 61026049777679)) (node (lf 7181279307) (lf 8264961095818015064110) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930637) (lf 6789149493632830849036) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 83418980732527781374738436) (lf 918841536836894748) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 6420241642551826022428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319253) (lf 139650191573046) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192074449) (lf 891790800135438350) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410069) (lf 11678277678) (lf 3825410069) (lf 3825410069)) (node (lf 1564861) (lf 8855446047466539712540) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 138554572243056) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672658288700) (lf 8707655926492527198244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15369347237) (lf 16107462768) (lf 15369347237) (lf 15369347237)) (node (lf 106115557171377) (lf 139648580960286) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925283) (lf 1071953475719790619) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 882806690624864312) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3277113) (lf 1044942874280263748) (lf 1335435)) (node (lf 1450149) (lf 1135039058432458864) (lf 1450149) (lf 1450149)) (node (lf 97926681115941660810297348) (lf 8855220876281263800364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 114359612211280) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835723) (lf 3473789) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477615) (lf 7527136356769936703512) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323589) (lf 9371900848231422787630) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 7305793435686459179020) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230220957885309074) (lf 918823944785068062) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968418967) (lf 7084360458003596869660) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068439) (lf 139650862661696) (lf 135804653068439) (lf 135804653068439)) (node (lf 13724904574675183108148) (lf 792714906867990548) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 990895282651873428) (lf 878307492667850806) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107765) (lf 7822203200455068467230) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1071941932861472780) (lf 6510338135) (lf 6510338135)) (node (lf 9408965512754617893054) (lf 6789194543922755797030) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 1062963869859545168) (lf 10000375941)) (node (lf 24741897609229) (lf 9371648634557661675544) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023060679) (lf 109962706092076) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 7231763265011608305676) (lf 16040911015) (lf 16040911015))) (node (node (lf 86871016292486) (lf 878288798956634136) (lf 86871016292486) (lf 86871016292486)) (node (lf 1080969475564880044) (lf 9298077831044803428376) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7583965261) (lf 7896107282434980642868) (lf 7583965261) (lf 7583965261)) (node (lf 140203773452463) (lf 8707908114877520871436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87421443301523) (lf 783720904101576748) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719541) (lf 8855301932278463594524) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510157849) (lf 9371954905720602493000) (lf 6510157849) (lf 6510157849)) (node (lf 17114783987) (lf 7674593214670058078230) (lf 17114783987) (lf 17114783987))) (node (node (lf 253977) (lf 954870336271843392) (lf 253977) (lf 253977)) (node (lf 4362592311) (lf 8855256897381701435422) (lf 4362592311) (lf 4362592311)) (node (lf 8657838161) (lf 792718756500865044) (lf 8657838161) (lf 8657838161)) (node (lf 3293443) (lf 7674674293757002055728) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1630343) (lf 3391835) (lf 1630343) (lf 1630343)) (node (lf 130304812916909) (lf 7527046284777389129752) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047094345) (lf 8855446056262632734764) (lf 7047094345) (lf 7047094345)) (node (lf 16175145161) (lf 7674521151578461880332) (lf 16175145161) (lf 16175145161))) (node (node (lf 1543675923) (lf 1143997876692082712) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 6420178592157042720796) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 9372080995515052818484) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 7674638246268285353998) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026202252887867526) (lf 1008913530458210348) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526425) (lf 116558702215196) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 9372081008709192351820) (lf 1810635) (lf 1810635)) (node (lf 135256306679992) (lf 936831194455736342) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 319523) (lf 1144024264971190339) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 112160789856286) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 792724804284579878) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 8707908134668730171440) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2885804043) (lf 3457393) (lf 2885804043) (lf 2885804043)) (node (lf 97318524510351) (lf 9371729699350954491928) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 8265006131814288850990) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 8560036924712169029644) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86321931657363) (lf 1008895937198424092) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 7527046286976412385308) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 9371954895824997842998) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132506789224625) (lf 936826796409225230) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416393367) (lf 1008913530592428078) (lf 12416393367) (lf 12416393367)) (node (lf 2056381) (lf 6715389548831227346974) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 9298167937122211463254) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703804) (lf 828752499980042276) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8412526040113556504708) (lf 16912449603) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304816) (lf 9371900839435329765406) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876069) (lf 96767426166832) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 8560226100085774745656) (lf 3440941) (lf 3440941)))))))
set_option maxRecDepth 524288 in
private def p26090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62482783b522fa43041c483830466455c11885d122f2156c2ba916f0b3606cc0d88db922e2038412a82fd0e0e2a7c82d81d315a62aec56a910f097e19dc81f505b954a32dc63f8d271a4245cc8bf4a9f83b2075454f8aa922ea29c45418aa70eca0e7c15187ad20b543061da904f031218ec20691890ab615848b78db9086a1884135826501360aac15c80270d861e5486081b0a31318ec20691590f2a0f843655187a30e07640ea88c4a30f271c0e988dc8ba30e0c1bd838d0466455c11885d10f06291c82680e1230b03040d6518388de173c238807700f242943c1904f076a45f43ad515983120ed40d0809b209a009c8ac80e1072215a40d8517ba22245ea2e8c37b07060adc1ff45cf8ba2156c2e75181915e20a61ba88351051205e4488816a2ff0a8c0798f1c89cb10342f284e5086a16540838502a2fb103430e84350b2a13f4826517ba2f628e40dc8a50a2f706fc0e48aeea2f31884206904f086a45e42ca904ca2f3103431090ef020e10d2523d17922f607640e28a46a2f745e452881c3154945e60df81d503a62f3a8bbc0c103652b462778a8a95472a8c0ec8ad0887321ac8998438a2eb2a7c25e8aa4a2e707540e98d21196e1c6c69451718ac6156c135838322ae448c0d880e1033545be2ca85890f0545b60c481a0a2d70d841fc516987aa1b0a8b3d16322ca1e0e3c18a2f83b207540e78a2ea2cb16bc2e45163a2c6074c0e181cd1449458e8b18a2f0372291a8b1c1bf03922b928b0c0830155457e0c781890155457644a8882a2b7020c05f5159813641340718026a2af07941198026a2ab0c1c104515387aa0fe28a8c26f0d89453e00c85fca29b18d48a5c4070871452620380570875221643c8884a28f078c31f85fca28b193c10391438d8e21aa8a0c017003a02fa89fc89d10a72244429513d96de06e45fd513b807a10ca89ccb770372301a89bc375105a229c410513587820fd220ec405083944ce4498840a263158c2b884b0a25f07740f747758eca1dd2896c05b00f51c3e3b6870f0ae544ae16e8607006207c2894c60508ba1942893c339224b1fcc449881aa24708c404480bca243038408e511f8b6a0f943ce40af815e0034058506787ba419a88ec3d90ed61cfc3cd511b874619f43bc5119831606c22a6c5ad2229124611882ad0521122e245854d0921445e2c1905b8cee416a88ac76b07b21e72889ca3b037e2bc2888c1d51b0f073c0e28a249b0b36146958d270f4234a26c2cd871b0a1e946c14d878f521ebc6c3510f95a62b543d78aa48f071e0c51c81cd15491e0e0e481d31679100e2cb8782824b1da43c087830e1a185c2fe411f823e003c092440188060ddc200510d808e10ba885c087092a02b2883c069220d44263b5873f0f36159438b508f855a423a870c15f010606b2003c00700024382883c40f0a424416320844ca2071b643128652a203181c0f7488787be1e6227cc6f9018913ce27984f90ae51ef631286d50ca51eee40d881f0f761ef4443887121ff1cec2ea8650a1c7001c00090e2a1fb011c09050fba1ce207287cc3b3076e07fa87bc89310d543d63de88590a891f2e00280010f960ce2879c0e102bd1e7e3b5879ea1e321e440f50ef881a078402480268f9703ec3e5881ca1db13a42a2446388c61fc26dcc619095210d23e5c8950f9536de6dc8db70ae543ae3108049086143a6432883ca1cf22543f450e588ce1fc631c90da8f831f043f8408d831e0232871c6050ca2428c20f50e18a8a429c20f50df90f2216286ec40f088d436e2078448a1b3191414650d3881e434a86bc3ad169d43563b582150c7e190c3cf50d38c8a1122868c1e30429433e0708158a19b131c2e447d98b1e1f62865c3b5033d432608b90c7820e009a862c1030222009a0cfc595033d430e2c88500a183039c1c850bf8c8242f6207844ca15b062485650bb83c6191410a50b9875a0ffa855c189215542de43c87cc90ef222443b50b58b1a163c5ad48b1911222c2859c7690f0542c644a8838a15f226c3fe509f8312427a856c59921570eac0d050a9907a21943f750a79072225442b504f8b32413a84fc59b213d42961b086650ec11e663b58798a14720e444a886ca143062c0c780bea13f0ee40d0509d8cd21a8a84dc2b1211921fe43f86eca133204c448889ca12f08c414650958bda17cc36048a58bc2178c36047c58f8a228243fc8a5114e21ea3e1c7c310fd41e61d09078a12706e45eb5091a0aa225a847c3a907f142361af83f8a1170d54828508981460682843c1e503ce0e42842c23104d141a63b29068a0d70efc83547d591361f52841d07307e942060f983af04c541fe05d81b2a0fb03a40d8481191362042208c411082615ca83dc67904a141e62c386790ef141de164907584620ebc1c85073a0b220ba838c3b120df042c826506d834206741d88120a0d70b0c18a50698b0e1dda833c18b028e06c2832c61d08651b263f386c791261fca062c6c70bd61b22061c0c3002a0312419c8af07ea1f1e3e3883290172204405506384fa21ec402c8a7100941860708026a0bf062c0d9505d89b6140a82dc6ed0ef221f482cc89b1131415e02c80be8fbb229c3ee48ad915a1f8e43387e2a0ab229c452505386f20c9a828c3a707f1413e0c480a70fb30ed40d047c58f8a1f620cfc189021a067a826c189033d) (q (ReplayFast.packedGroup 6 0x2194446413b800604ea319c63322a946f633486a4a37719a436250f382fa43ca8dcc3ed067546de2908f388e7b08e41c847398e7a176c39c51b583be18d410451b381c23c4a8d8c271040d46be13780c6a35b21148d482068c63101c318850f087509761f285b52231095612e8255072146ae1788120a35321943fb51a5908a469432551a78c021942365c63b0ea217cc36551a590ca21ca8d1c31d1f2d46861398206a277101430684eb083d14ae2078465227514a629485650a55467e03590d2a33b136c293519b8e1a18742fe519989da107a832c40d20c9465e318851508750cb6320805f08950cae19583810659465601b9182809b01340d38136a2570774895519383be45f28c8c00f001605628c6c00b02b545f63158053041111162078444a2b3077c06f8169060a082409d87f5222721e43e850e180ca112217fc7470e92057217dc2ff06f20bea81ec5890b56172281dc1490b66149a81cc10d0b2a140a613c399072a0e5c61341618ac2156c1ef879a82bb058400b815c910f1d244434ff981c2046a7d6c4cd0b9d3d762c485c88d57007404e906c8d4f1aac2f186a69eaf1d942c18097223619f41288f4b913e200644088009e7f2b1c25f8ab49d2f18a43284aa3845e09f2058d15900f202c4551807922fd2afe27a857295470eac5514899845e1abc13e88991136201a551caa3146a073c5624aa3839207545b14a93810602a23afc37d06ee16bc0d9421587ba0f8410a40b188de173c05846478c8e23140e188ba8c8f06fc0e9891489570bf421cc1bf084b074c5e442fd954209fe0e18a4a83630f6c19241a181c2056a058c2fd08ca11c4237840d00e201dc03c918d044e087c10c81a1036202c4054878322f6109424c84ad003e063c041808505620f5c15e81ad036615a42d985b507224384062831f05a219cc32385fc8363068420681891d2e10e415883e1230e06c43af8189081a020c13f80ad004e0e4425580e3209910e60d0844f231206242069039207612ac04e904d08720afc1eb81ad036603842b49087004d10e60c482bd230e009c07081ad035e0f742d9903d1e9610e40b68aa31f5a2a4a21ccf391eba3cfc7ab8607157e015c20384389f5b14441828fac95272a6c0ec8a929e973fe47a5851102de2a8a81ec5c122e940ee81d82bd22fd40ee056801f0312103415f83d70ebf06cc0d8855b0ebd40e60c486cd057e0f5c0d9855b0ad21d7a75ac7a714ad3aae0e28a429d2f397c73ec1d5038a292a72fce5f1589351e26284bf1a8d397e0df8bf08343113c72f917b0312068272fc44f031606843c18a6387ae0ff23fec09716ad1fa688987fc834310340cd81a10b2a166c2cc8db922fa10d42ff87e901ae397c5318e9b1d2a39dc36f84070c52015c21cc4390ca9298e06b8a631d023abc31580570ca221ac44988412295397e74c8ebf14c705e42e08a6515aa19f455d47e98fd240ec75a8f8f1ffe40e40f790fb14c51fa655f865110d6224c3f988410fd239b47558e971cfa07742038057041210ec18083050a1243cc72f47e990e221e440f87e9207a298c8004abf8c5218ac7d647e990da21c444a88790fd2207c0f78f7d14c63e520f7c1dd005a09240f74a6382f2298c04b8abb157e464455b4a6394ca298c534919183b21c6c19e518f81c204828c6c0790ba245fa8c5c1d31589462604180c0a30b020c05e5183810602b23afc18b035a06cc2d99087081a4134070802702be0274042834f22fa0e4418f875ea2ff45e48bad175158906c60c485610ad241340d881b301c2020c013517983b245de0ea8aa0a2eb074c68c50e1815245ec00e818f21c145ce84383910e2a0b4a8b8c5690721139653281bf17150bf627282b707520bf4891c3d722d5444e44d88a8a0fb073c51d4491831641f42b942fda2b213941d482b700ee01e48bd82fd09212a7e54f8ad3038a294a54fc1bf03aa301a248d04f031210340cd81a109f636e421a862104d90bf603b84e5075201e48ac917b209e45f417e847100e22a7c04d8491056e01c48919113017912461d482b709220d843af83f9045a0f4c8b7c1e322cf190c10a515988de173a889c3d5211e086c14650c7a226072451d81b914a512461ea8490a183073451a44e588de173c272505b818208cc041826a89cb1194238840d00e201dc03c8783148e062482783b509ca156c8b78db9086a188482d826b22e20e0c0d9505b80ee103403c8783209e01c4238846509ca45bc21a86211b72156c1da8189148e026c82d8265070608c48bb505b881a01e48c3807100ee1e0c04d802708e21194272904f22de10d42f085e50ab60ed48be8189148e0aac06081b3035e0f741f2815120b513963c183b5209e45f40c49187148e10340d0904d0136009c272810701c2039421a85e1218206c429283dd07ca416a860c783076a41348c381890342026c01380e1148e43041c18231230943063c18a470b6616d48c3915907ba416e3a8875a85fb11bc206807100ee01e417e85f70bc6430482d87830312413c1da84350b2a0684826809b218d416e206905b0b92459c2b5904f076a1f6404d904d218e10d282dc40d20b5430617e86690ce20adc1d482650446100282dc5890b1610d254fc09b22f10bf6238846f00e201dc03c918305fa1c1e15b85d186c2100217ec5cf0d5a10343c18a47230e) (ReplayFast.packedGroup 6 0x144421d884510ca21cc8fc914290ab14541778f8908b2109c01c8629080e016c07091a30876210444988550a8a13a41ad81208f7b157429145158a2a0bbc7c484590c52101c7be87bd1e7214448d4888c8f7b3e2417784590a2a109c01c86291ba6016c07090fd1eea2a2c449886b22523a5c8f791a70ca63e0c2ff8f951f221b3420687bd09fa36e483691209517077c20387f310822a2c10450fd85de1454100864916970a5c1164a8b88760c04284815e8a2b3dbc10d8f89084e3df45a58f3915160bbc314840708b2144421d884510ca21cc0f190fd220644a474b80251f263e0c28a863f240a3e5a5a5cf8901c22d2c422886510e62a2c87ec2ef08b218a48948e9723de469c8818f830bfe3e547c88f93081a13f433490fd0e4a451a5a5c05d05de11643148407087618c42848f970646057a545c2191ee9109e7c484271e262a2c7cb87551f323e542778b4b2287089c7ba4b4b85de116431491f510e221e442c85c30a912a2e17784590a1e18c42a3c841112621542a38f989107077c13986d922891e568a1864e8867057c00e80c0884f3e2421382ef1efa1164789807908663e548f782e109de21c443c881f10b20cf40ec854888670bbc3148f1308b2428c7c1803d081a187421984e91106175c7c88795234d220e7898dd31cda474c0c98f990b9e170c5a5479585de1164438887910b2220a213cf7d1e260bbc31484271ede1e5479c851122b11e5617786291e2611647be84271ede428c7c191cf1f2e1e54449885510d619442ff920f09d2220e2a485c31f311e5602d81df05de18a420387f310820824103843b060209bc284815d02be00743ca80c11dad1e5617786291ba602cc8d68f930f2a1b2a384c63b0cd217f2213c2ef08b218a420384271e72144421d884510ca21cc10c91f91ee9109e78992111f2e190c0f182ef08b218a42038067064608647ba90a31f0647e4436886b112a224c4418841087614248f491c1081a0bbc7be8f1323363e5417d860305c213bc5478a8b0e3e1ad438485fd084e476a8cdc40d0e1a466c35e8750a14700cc89490a32331484617784590a1e18c4420889310aa151427484ef09da3e547c1861d241f103401e80b1086548368a18650a41700340605209a3d2193a355c5990d554666202860523311ef61778261095a1ef435252078c063e5c3aa8f94a3ef101c8fb47cb9bae374c27487cb05c213cc7ca4abf8e1e15cc07484e689f713ec55f520585de19448d386031f223e548cd87bd8cd23e4c3de8f98a1ff189c87f520383be09dc1035201880a107a8ffc1df041122360ef862b111947f6314914aa35b077c31682772359459e31d91ba80cf019c0f1832322cd47ee31581df04121fe441590ff90ea223c87f51f985de47a432951f78a2210ea8fac6e90ca546860ef91a0a3e718ac8d851f1810e15ca8f7c6031d2d47a617786e91f3144968518e969f1f103c0348521089533062c885029117449419d443d8c721c2a177c43d1f1e18e4177844f0e17103c02f8448887b3e3c7c4840723de012c02d805d1e723dbc31a870b1efa1d5c3ac8f971f2a1444189843c8e173e3c66091e8887b1c2c39d888b10f2210c21e4cc1a3de01747b7805b1e7233047c451ef9f1e08ac7c48f8f04523e3c32c8f7505de11447c1840d1f1e1854227803d08663df410e8f6f00ae18d48f78f970a1e0c1c31987f90fe620ac449888f10361cec3858f9509fa3e6478983ef02ee0cea8f7cf7d1f1e0bbc2288f830c2a113c206803d086210cc7ba821d1ede330479c85910ea647bc27a866108a23e0c01e817b01c23dd47cc83ef1f2a10346eb8dd323e20c040af851f0e8e15cc23d849908f2125c01386c11cda3e443be81e51f26091c369877304ce31928f8c057236a1fcc449881b02f20cea8f7cf751efa3e641f78f951e26140c17d82e10aca171c20085c3196d47a61148f748ccf091c30484850ccd46e600e80c69983015c182817123ca1fcc449881b23712086453882106e90bbe660805f1982012c7c78f8923d2016c02e8f391ede18d43ab87591f2e3e5428886310e160c4c17751ed87b20ffa140c281072146c60ef91b0a3d704bc21d51e99f12101c0258f7d00b6017402c8f391ede3b5c182863502e2144421d884310f21f440d3813ca3cf17cc36251e5860a46d2660cf8f0a0e33028f1c03900f533067c7822b198208a47ba91df23c3199403d51df806e477606a8e6c99833e2403c91dd1e7205ec7be821d1ede473c6608f968a0f103c31c846b08911416282855d0a0d473e02b91ce99833c4c7be87531f32173c7ca82fb0b860b8466051dd843a3dbc7be91c5860a18d402a84070a22471421d51db9e263df47ca82fb05c22a128ecc1751e25468e284850f2346057a8ebc02f01be13b40c980f68f2b1e543c981b2a3ab103421951a9a35210ea8e9c595033947462f186c4a3870dec145519791261f3a2ecc5d90ba6223618282088baf103402191c28a2b175c2ea85d30a2a465c18482ef908a223439d42e985de0ba41c851cf8c6246a4319c1df0c6546de1838305236e3e5a8e6c83909da225442b85488ccf199c33f518584de06948c251cb8bde17c401351c984de03028e3c4070626465c8e2d1b5235346a442251c3895a10c28e0cf930c5b18b48a545478b86151a8dfc73f0bf94556284844c911b))) (q (q (ReplayFast.packedGroup 6 0x1516411837480131efc004452b8312474a28ec63d0889145e028862c8a1b163c8b2450b80ae46d2273c40f21c108560f1821483df182c0f7444d80ae4532201c7690805112e206910c88930f54847444783c243e221ac1890fb110c62c590b481d70634075442f8eda1c5a11dc1e5047510b63b58796884f1dac3cd441f8ed61e720cdc189033506760c4819c834706240d141ff83c207fa1f7c40d085d0d062068434865b1dbc33943118ed21e02185c7690efd0bbe3b4877c85a7103c225426d83ce0b4a133c41309cd06be0c581ae836b062c0da41ad831606b2105c7690f0908261d2906882eb10342184137881a10b209ac6411f1d03de3b5911e809b10348754007894210c2000c00700020bbc32480b108e9001e0008f89084e015c7b782191eea001c026805b23be01ea003c04d00b600047c4842700a23b5c02b8f6f05de05ec789862908b2428c7c1803d04323dd420681e323ba001c0418081827e009a003c04d00023e2421380511dae016c8ad91dc8003001c000821b0a8d0006177808108ca3e0c2278f6f0c56077c0038165009a016c85191291e2621b44358895112620e43f981351efa03dc000820704de089c7ba8271026e3b5a09ac179000d02067b78007081e013402d84470892145c28e85f10bc218f47c981791efa0bbc315800702ca103c026805b04163b5c0408f8308ba44a4851886d1e26225401c80e1107204d40134081800e103c026805b1ba6375c01e84310a5616442b9847b02ea46cc0134007800e013402d90d3000e013402d82ef1ede18ac0408f7d02fe08247c1845d2146478c7894209809a05fc003805b0411082e026817f05de18ac0ef805b009e09dc10387f9105621d48948f83041300f403d4081809a001c02d82ef1ede18ac104820b1ede001c207804d00b6111c8db82ef010201340bd8f13000e103c02d8447028611242f085f10a3a00f42958431004e11ec3e5420b9ede001c207804d00b6111c8db84490c7a3e4c28491071f2e18cc3fc882b111e1ce43c48f98841301ec01e80391f063c4c0cbc45d214502067c1845d032d001e02680071ede086c7be820902f6038401c864501020bbc2328f830c0a113c207805b220e11347cb85090c4e19443dd8871067221e416a885921da0482104c0071ede191417784651f06113c207804d00b63c4c2768a8b1072225442b8db880ff1c343a8400785de18ac04084651f061814227804d032e441c7cb807f00720384104820b0a12001c27484eb02423e5416a82f11efa1eec19c420b809a038401c808105de11947c18605089e016c0af865121c621c427488790242207c16a834106723df2104c2ef0c0a06ca07bc04d01c200e41778605080a03da03fc2ef0c5611947c1844f00fd06ce31581df241a0822040c2ef08ca3e0c227840f009a016c6e9830101023dbc0f18645217601e403b9107089a3e5c28e862721463c4c07090cf004e085405c81b28103113c2328f8305de01348838f97032e0c1c7be862b0602181402d820b1e2600e407090f30a121944438887910b2151427484eb0101082e22784651f060bbc31590a2832f0bbc315804d02f601fe8518f12809b3ce403f8f7d02da013402e8f39032e01547c4864521b601fc026807904320fba0cbc07f1f2201320cac26706f609b203fc21b009b3ce40b78f391ede17fc0268ed705de014c213832d08ca3e0c302844f0c56077c03f8f7504e24834103407f844e17fa026c053084e0bbc19684651f061814227862b00be013403f8f13044e3dd40ef91e90c9e21b44358895112620e43f9820704de04de060813580720bbc3028405003a020c736802f01ef107c89d84e9010346ac7ca407f80a6109c19684651f060bbc2278a8b107a219443986050c56089c9048f74809b0bbc0298427065a11947c18405089e017c207862b03be37546e881811e26037c2768a8b006620f441b883b10ca224c43c87f70f721f3c3e6800923ae03dc03e8e6d032e06540268ed700fe020418991051f2d020602981df0416461409a407f8a1204dc0d280be809b014c0d3804d010201fc09a850d0a160c2c188855906ea43f443145d588ba4662196c053084e017c19683131f2e190486d432d80a6109c196805f05de18ac11391931eea1fe44158875111e436c17786410c7a3e5c7c986d90e76175432645ff9e723dbc029842705de3df42ff8305089e464c3f987f5112621e440d87d102e20cec19681c302790cb6207832c8bff3ce4213840f05de3df40b88f911ede077c315830522fa1fe4415885b10ea44a43288f830bfe119429584e90a8a0cb62848513065a3e5a7c8c2191f22467c2134f9180f23df479c817107dd36e68aa854487df3df47ba8f9907de173c20085c315492a2e019919890ab017c301c63d21b5109e21391d922063ce4177842702ca374c01c80e110aa17fc30186010c0a3e547c88f8309fa103408e84351b7212b48364855a2063ce4070805b05de3e2422c8855084e05943148a8b21ee3a5a881c2ef1f12116442a842702e221048e392071ef9175e30c85d69083077c31484071d2e21ac44987f3108247ac104507787b641da87ec867104d21567b7821b084e151e0bc8f7c8a2b20ac3fc4427884e14547c4817b1e72144417784590c52101c2a3843a8a2b0bbc7c484590c52101c28a88551e72) (ReplayFast.packedGroup 6 0x34da5a7c2b107f12d2614b911a8f7306e445685a907a21ee445487df0f2206a439a8127169e321c5a48c4787aa30a61d59184969f16ac61447b9a0b2311c2d585cb0aea163c2c5858d169e2d143d087b8988f22b46438b4918830eac406c3d523bd0c3e5eb85a907a21d9c3398aad1826061c14e822f1882311c456827d100e203440581b90fc622ac5a481a90f220eac2c7904d061e042c2a2839b197d311e05b8bd6988308bc14e80b70b5616a41e8827d101a202c3f188ab03521e4409387351853172c2ae8526982706e457e83ab0b1e484c623907f230a30a41ea8c13016e1abc45690d5188122b62d483d10e6e22b2909c58f234548461d3835507f9483e1e885a90f0948361ec83fca417042c0cd52098cee434e25d887e8eff1d443b043a18742434c38d877f11464762903c5830ef148161178f94a3ff0a7488f51f9874e0ff2456c1330f2222b40d451f790421fec12651f586ae0ff2556caad17ad47ce3e28198a3df162486a51eb81da066a8f4c20d0519479e15e8400a3cb187c30d820aa3bf0ac41ff51dd87aa0ad41ff51db845e0a7412851d98cfa160c3bd51d7877242ca8e9c5830f7146f61dc819e86df0e5c8de882f07ea0dc41b7825105ce1c5c3ff51bda15e20448de50998e3642628dec25106e60b9a348c61723791a1634886850bf9473e1e2878ca29b0e7c38d87768ce745345eb455390fe1bb42a9867310f947361d4917d2235472635787d8a38f07cc16582f4a3830aec8f6514da29a070c681519f876e467a8dcc1f305e946de3578784a36b420c3bb51b38b1a2d3a8d6c58f20dd46ae2c68310a35342a424351a78226140a8d0c58f2341468e2d685caa34310d4826803f013603fc0135099873e42643bb519f8b1a44128cdc61d02e917262d685c8a333137c075519387b216b41fe8755084d46161b183fca3030f641d483ff22fb427c2cd8261216543ae08582f8855b0ea415690eaa2b3136c29251558576446a8a6caad228f0d8c8a2c2b70801450e2c690d4a23f1abc43f50518bca414288dc3630801445e26885cea21b12fc3ec481990162062556c1bf1559441634a90b2a19f01a4867487f90fe1e12339c6730919440e2d79066a1db1d9c39b82c321d944061e9834b07f943f63208444a133426417341198232413287dc67d16f543e61ab8400a1ef1cac18850f58e520c42876d1810f2143ae1ea83fea1c70f5414850e18b1e215a86ec7370f1943562d585caa1a70e6c2be809921a303d40cc50bb8b12172a85ac6410e1542a63be88a0903f011c40f50518be61a8219fc3d3067e4142851c20d0515423e2c790aaa113163c8b6507f87a60d241fe446b89da152486f8033107636e20d0c17b03410b4e23582d2a0f73d5c16f8f6ea0f300d47ab90a9227541860309060a0db18d4103506b81c609b2448c063112141a603091b902c5419616183c720a709f440585469f3316b42134f9780ca180a7cac8210ff609427c9c5ed23cd1c462d9905e8ce31c4413646218c4201241a0423b8ce208ea7c8c0e504cd3e3e30a846d000d20f6023883c800f010c0034f898e7215627c1c62f2341118e03584629eaf0b7c7c147f180d21fc231cc6391ead3e0e30781f09efb11e41964f7583e23dbe87d83389eaf119c2734f39a41601ea789c02d048644ba76bc03305ba07c274bc053060a47fa736c3ed0679374e01a84531ba607c26ebc55b0a4d37560a180ea90f3439c43c4dd3a1ce21b474b4dd18aca17226dcc4ed24012afe16e912b21f60cf2545c611225e42a4900484380aa144487a88428a0f017c28348b388fa1342453c10b0762226e2cc904c912b0a14060444d8c6a015c139844c912718d402b86c72392081a448c289111f18fc868488d82e20cea02ac05523ed222639085fc84af095c43ac66d10e9220e4008546910308e42fe487990da192a27ec4fd068121d6042823a90e716341774317862e057a434c0531119219e17884fe90cb0f541fe4863a39a1e02430c5890a01217e1f2885d8b6a417a42dd0b110da44a242cc03d0c2a05d242bc3ab2099213e1eb81ac909b0b3c075484b8b32067232ac5910a0215b4258465386a20caa2e9c6550ba6194a422c5af035d20f627e90649073017c86e42d380be0b4a41ac5b5036920ae23d808c904f47fc00487f6904b013c8f94823a0a60fea3f2c7630e1a1d82226c7e50899207e30c8174902718a40cb47f98b5e417a3f9c58f03391f964238515040d0b4e31c82d28fb7104455f47d98eca445a3e8c18920d91f3e31588828f9b0e8c7ab47cb83c643523dfc3a320f5001e20680068ccf1b4c33345d980a617623ddc05723c907760ee91008f731d9488d479d8b3242223bdc7650ef507b60ee81ec83d707740f541f183ba07c20ccc1850331108620284208f370cc483541a9830e06a2101c1df040510ee203843a840f077c103420583be08123cbc3e120fd1e2e3b3878a8f231d9c3c8478d8ece1e323c7c76520f11dde3b287768ef31d943bc47858ece1e3a3c0c45d15151dfe41a87da8c5b219c316477d90ce213a004c86500111cee43288448e73220442647179122204a2ffc89b0bfd151644d85448ce7226c4254633914e18ca322c879116518f644487e48bbf21a42ef455990c21562319c85d0ab118b643185588bff217c2ac4375904e0dd22a3c82506e9)) (q (ReplayFast.packedGroup 6 0x158c2b7850109da312228bcd8b1b26158c2b784730dee43946ca8da50a021b9422884ed1a7507760ee87ef21d21752241c44f0ba509d601e803b1b9d02661c6838501324284148409986fa0e34134802f0132120c4c285170312062c39d8d8904ea2bdc0dc8b7c8a2f158c2b8802f007a12d41be838d04d202642418985031e062c28b81ef0fd621dc33380cb017a36c228bc03d031e062c6e78485182a09d405e8daa890726146ed860b1b3e07bc3f790e9007a367c01485710312158c25a8e0d090a2bfc210803900e637140788a5e84e7064c57f4099807600be1be838d04d215c40c68563031e00bc24181e103d243bc4a98027096a209404c824724161f3c1128d988133158c2b884b5071a06241c28d9d1c4a085c1468de104e625d404c88e8890700bc1be838d04d206342b583850ac6063c241864d130a253c3fb828d03c6009c47389411b3e1b4c4b185171b32369420f90b312da259c3c487731b461d4c6d0494183124852473c9850312239c04a8d9c8fef26144a0818f0316031c0c6818f12aa078c3fb4985930a35046ce464d890600bc1be838d04d215c40c683850ac6063c25a840d004e078c146873b12aa25044c2864d1b39261612182471bb125564aa827504e2378a4aac5710ad6158c2b78dad04e636da39dc18f0316031a241c02f06fa0e341348571031a0e142b1818f031637d46c88df91b9a120c12484b5081a009c0f1828d1bbe250413b80c71b5d00be1be838d04d215c40c68563031e00bc6fa8d9112a6373412484830e7612d2241cdcd049206340c7894f090612146f88ded081a009c2f4846f02e9254e6c88df506fa0e341348571031a06242b1818f03c243bc01384b51bda12144a8809311ed19366c78d891b1a09c41228940805f00bc1be838d04d219340c6818f104a09141238d8d03c2009c123818f031a09146c690ef0ac615c425a8d8f071a0e14850828b1b12254c138867d12e9254e6c7838d06fa0e142b1828b1b1209c48598984904b0df41c682691049253e0c6818f129e2544013447f92a6120c23f8d9292a7365c2428e04904b06340c789530fef2554013473b881a254c013402f86fa0e34134818d031e3674017802703c237641218952805f0df41c682690c9a37846ce818f031610342078e0b1c2e00bc31a80570e7637641218611225e1fdc3f3473b8e76089471147f78d8e46c4708473b9bc2103c70b80570c6a103470584530fee1cec8a547f780ae18d40c7818b0fee2094708c207235e36ca326c571031a158c0c781e3004e103425a864d1b3a384410b8dd89c23062412192168c9b158c2b8840d096a103c90582450c1625443268d931b2a00d47088d990dc218a4229887903b938462b18571081a12d412289510c9a364c23f8d970dee258c3728da48c9b0914206802d090a120c702864d1c0e1bdc4b186e51c211936122840f081a380c30586e10c520774873886d0c99482e0c4920b048e485e4a89215812a239a905c2171b19145e6ce8d9f0a2e1f3e6cf8d9d0c020df41c682691b2206341c2818f1b1e0a341398941048a36340f090ef004e364c2078d9500ae114c3e74941831a063c4a0893f004d145e31286010d9a06340c781e3004e10342078d931b2a114c327886b2266145a6a0c2451b19145e2078d9508a6145c8508d888d1f07646a046838d061a3c2fe51df8826103c2924ceb8772166c67590b30e42464a8ebc76f0cde15ca8d9c5950116020c2b9837f22d946b684f803f0fc505560a88155004d464e34686810bf9055e1ee85b302ae446286bc3dd028e06b284dc5b3029206ba849c5b3029244626a1c3dd02a606b2129c56d0ace149a127c25306d2093a6a0c1cf038a2b9269ec5950e5233aa3f1c59b0fc534e608582fa9a6f166c675c3b9062133a62f9873299cf166c8eb461f8c3e07fa407c59b101d32261f182938e8e16c4213428f85260e0c147452b821a14aa5ebc3b124150c3e1878bd71a0531c635d8b4c988b04342804bd783862f5a5a6c3e3083d2ab62c79070901f042c3f145c98b1a17223f1c3b9209919ce1dc909f094e100a2a3c3d924210dd62c690b2861f19cc5eb8aad061e0d7c1ba91e718890dd61af837523ce151a3e6c22f05361f322a3c547038a34f22a3c35f23ce330c1d381b9235a2d321bacc7107360d7c0c38401052e0af41588c89037202dc1e6822f169a0eac0cf858f211e484c83f8d3b209a023c6a18ce901da1d9c2d482c31f2a20841ba85470cea203c3f1880b190e06a413c8d41060a1c6c1734cbf86be479a638c1c506be479c69e430f97ae0c3c6384cab87aa426a638c1c51a650c3e366830f1827468c2e78b2d8b161342218c3ad0b1a464c188430f9a722ab418783d3185210c23dcc3ad20fd0c3e5eb83d10ce62ab4609830f03720a9c59683ab033e163c847904d19ce023c076810b19560e6c3dc8ceb190e19d48c283d518e208bc3578b4f816e22768ed827d100a1fea3dcc39b0cf21e842bf871b0ef2227444f871710021efc8ed837318e20b9c1ea832f169d0c3e5eb830f0d5e06e45568c85188e2d1a218d093168d0c3e3398bd7155a304c18787b908621e840dc90d71a6e32fc64350d78b1e46ca65fc6cd222e173c253909f168d321e1d690b28863304c5a485a907a206e4068887f0cea19e433d8431190e0eac86b4c87a166) (ReplayFast.packedGroup 6 0x453a0c7c6111dad04a613084a7015d036606c81bb038e240206cc8f3037a2722069c1b9038623ca066c8ff037224b204cc63b0d8901ae03580cd1c3a11a470b84731c46034c70580991bb21844227912500d6033470e84691c2e11cc71180d31c1602646ec8611006a113c0c68189240236e42748dc30072048c16a8dd2813300ec03580cd1c3a02642398e22813307840698e0b00d6033470e818d0ad6158c2b7818f08d2385c06c8e2909fe13ac094809900de05ec0138dc923be09ca094c0cd1c3a01ac0698e0b08d2385c314812881b301ac0668e1d08d2385c31480d31c160364094c1971b8503660c6818905e601e408d40d3819a3874237806b80d6034c02c8db281a7034c70580cd1c3a03640648d9c81a7062c187806b00be114470b406b80d6367485080c91b6501ae01b80d31c46033470e825b1c2e180c7128625081e03647058605031a06240c7847f015201ac01384e7047a37840f08db31bb2013c13b80350251096e0698e2303160c3c0668e1d08a6382c06cc0370942457a069c38d06fa06240c78225045200bc1328037015103360c6818f019a3674233840d0086036470b80d304b60e1401389d704520a2a1c2c0d3070a08a4711438580b6372402e8de101a6036470b8457238a089c700425b88ce096c038841c84b7113c1c28db301b2385c028846708e2388c314914b108e14540c581e3124a378405b820681b3119c0668d9d0086119402f80d881a7034c0668d9d096e0e341be825a80d706340c781e300d6009a233c4b70ac615c425780cd1b3a00dc8af4129825244ba1fcc2850185096e13285710312158c0c780af0152010c25740d3819a367425b8571031a158c0c7804101a643bc1fc40d3819a367402c8db304b6034c6fa425b808206240c7825b01510fe6257915e819b03346d98385831e062c82b428b88ae388a06cc47f21b5031e2c383a50ef102464008830805f00bc03c837d03120e140c5809107f2458a048c02f00f206240c5836122c500be04880d50122062c187802f0e7611b2017c02f01b20e2c1c6838505160a4414680c708cd0a2e01780d907160e341c290a10c060a2c233c21d08cd11b60678d8888cf364c6cc84531b291056233845d0829119e70184591c0d10562288e128717186401e846f071509ce2888a0681b34284139809101b2105220ec18d031e103401e8026882b09cc04880d31b110c6e138897a84e7365c06a8090840b1c8418841df8e4210ba094c6c9040d031e1c68385031e062c06390d909cd02660c68189008a0472048c099012204a40d9c1e103c608b2094c091036637a41be838507f204a20d9c0991be600bc139845d082a16fa094c179031a063c03c812900ee009a094c189031622e445f81bb119102461b280991be600bc0c6818b0122056c0ac830106360c746ef8dfb0252145c233846d083904a62b7856b0a46103c6fd862b0a1206340c7818b0b7e009c0f08dcd0c0e06cc87f804f0a2a36bc8d78204812306340c78dc7090204a42068091004e078c6ef4129831a158c2b7818f1bda04a46df850109da05ac46c88d5004d04a60c681890ac615bc08e8867023502466e38053013237cc315802f090216fc6c8838d031a0df40c4818f081a43bc01382631b9a00b43038091025211944208dee8253230404988b68123014c0ef81890316232c45a88f5129a246c04881290256209a2dfc44f08ba117c6f68df10c320e2a240c0991be6086c6ef84810a2f117420a44818c56119c328846d90da42c401e80391bda1e046df44678c0a181c6f680491b99107631386508717127c0ba40999b2215c40c68563031e02641c58027081a37b420e8df1096212046f8856b0ac637fc2e385bf13c910760c7818d01320e2c013840d1bda103c6f78451031611cc187438b9b2207846e6802d06fa0e3413185f7013200bc309838b0cc61a9423e841d08e244c220ec44f03c2373423684671bda37bc3088517106e10721c5c1e31bbe07846e6837d071a098c2fb8613031a06241c285630716174c37d86a306221d643a987290e5637a41938dfb02460c1c6df82dd1311174e0f0837d071a098c2fb86130ac6198435286a3226243d48ea451783c6377c02b8635031a062c363913300aa10ec6e3850902c60c04285447f831a063c8e541dd8bd61aa204cc03d1bda00a40178613071a0df404c86f30cd200ec01c82631b9a36fc352861109da11f4210883f0f8208ac76b8de8813300f46f68d91071a0df42b1856f007600e41318dbf0a0213b410e8df9071a06241c28ddf051a1cec6d782771832024c58a402f805e02640ee8415807a37b20eec0991b2237d401781dd049200ec6e641dd8ac615c420a84b5013236446fa8485005e0df41c6826903122bfc01c81931b7d026604c8d9d0196077213acafd012a30f2139c18b061d07768508db2813300bc1be838d04d215c42b1809903ba00f401c84b50a2e09cc13a85d508e611a4703847f1c0509ce123848504e6032c8508da88a2f158c01e80390ae212d40ee82470ba6121413985170c0637022e9c03d04ea174c2eac0d91c09174e3018e0308fe381c37b84d088ff182c370862908b211fa28bc5710ac6105422884b5187911fe43c81ee84e7062413941dd805215c42b1803d007600e425a8d93130a36346c581dd1b32145c23f8d8b1b26)))) (q (q (q (ReplayFast.packedGroup 6 0x20a641488a30ee9336666a87a119b1486e3d086af2015486639a8760a42f1c643ae47238e5a1c8c5454fc19f861b747e052158e5a1d8a905c4d51f7d046e01c811aa40f016406051ff81c60e428efc4bf239147662348524a3a3007c00880aaa1730f5415a90b8a3970f5447a4a8b8d7a2a2a8dfc39704a146e6005811ca36f005400580aca367008400980a8a15335c42618d328917122c85491d29ab30e9c4324afd95fa35626a3cd471ae146c644b8208a35f19f46ac51a7846e027441551a1815a068a8bec2410ee945be26186f0982b305461a82a71a4d432633c90c8a2bf108c861515189aa3f6a8a7c6170d450a360f281e3051945361d182a70cf21efc8a5cf4b0ee944c630d86a28e7b083c147421385921cbc392821282a71dbc39e414f82a6053c013512f807e010417d5125876643da87fc3e51b651ff600580c084771ff4582809518990226044823a9daf166c0c48ce71dae19a407b47fd81261ff2877c0970cf615f42a950eb83c2079c17b4e278cf21abc71349e5831210442cc89e4a1930e8c1288f4b0ef5364e6c990c918fd439e38c877b0afe1cc464e50dd8b0619dc3bd50d991ce0e0490848758536200e11788588efb21d41c8455780720472246c2511f2a200c2ab877d0919432614f829b1869428e2c280950aa50c36100832683f30f3c402830c821f043c0fc50a180c2056232fc65f0ec5394e04a8e52a12f0f3c357827ca1170f5c82f4859874621647a5895499ff0f1c1e78cfea0eb0c0c410506f87ae422a836cc6101262de22a9c4bf05460f3c35785529daf1da432680f70b6a18ec0924e298ace026c0464d9f89c21d043928d9e9c4b4464030905e822b0ebc08a80a10335388e44b90550eb138762b291189c2f46240d64e1180b60562706c03700f5382e02c91889c0f46ec82d4e058cee34326d7c5b51b5d380e116805d22dd223e02e888e8ddf19243774e0184220c9a6ffc7490c9937ee2758ff69b3b169448d43359b3a0cd43d78cfc8f9716d41f287ca9bf31cac69b4dc1900612e46e04df5870236ca6f9c1490305044e398811305f537c631d87509bdf19ec6ad4ded8e5e07ec17d448181ee1acc2404d53897e354a092c411024907e60fc82fa9bd30e0c1354de38d26100a6f0c55d0a4936de1f285b51b6d03f6332876281f31c94473400381fa000c07c4ddf8cc21c0a6edc113059637126ecc1e71b2d374e08591b89b9f1dbc11a83909b83105c3be848a9a730ec44538bd720de156c2ba87770e32239c69c83811b810c36186827a9b9b1e946ba4081828a02026e4c679045e09326e3caef016e2c626e2c13f2331370e26d90389b83417c02091829b7f063416590749b4302ec6d041fd83fa043c17d4db99f663d7c18290029b6f2f5c6d9d05f010636223b9cfc31f921dcc7e24db18b6a419a6d7c3911b5b417c0448d88820b041408a80269b57008405f485d87820f0c5d147cb8f96018c42e4da9853e0aa46524d518bc2474257ec985189a2bf46a84da38c9a1d24219438d87120dec1c688809b4302e40134491a23212440af4d9f859a10ba6ceccfb066a2b4a50bca17143217f26ccc6791899365e16580269aa335448e98c589b2341346c8916c9103421c44083909b2b0f0c1df8bbc9b270a7c1528c1c9b1b0f046c64d91807e02b26c7d16d209a00fc8c14d8d877e31da6c5cc95016e2fc26c4d11920be01840604d4180860d02219c5b507ca193488c905f0e8e01842194d3b803a057a61ec4a709a530662698d471fb9305615482a518bd2c56326809901ed1e7e2da83e50f3d2bf62bf86790ef12a2e35f85fc8f2b16543ca49558cfa255252fc3b5014e09a2503c0b320bd275e35d82af0e0504661d88118930b19dc903497b822614124bac2b30d6a1c0a4b6c4230a09084e2fe896704260c9a4b3c7430e9a17f24aac09704a1254e1d8904c8d6b1ad435c85fc929f0f3c8ff46518f5219424a6c189236525063088dd290c7117443146ab801a1aaa48dc3cf236d1076307841c91eb0eb48c248e989b63112473c3b121d523661db917c91ab00d45454033806636e218bc0e7062d232e02791b0904b0aac41247818b521e023acc3cb0eb1184e1d98612916b015c83648798afe4532433c3ad2419068602d81a090b30e8c8ec41198b2a0462420c58d234520d61eb87f88f3b06243ce479783161e5a176c3ab033d038e17680e288cf18742334375875a0dd2418c47110b11c261ec91150e12109a413c3d7212520961f186bf041e425a3fbc5af0b951f3e8b691ad01591e56826916d010643223c0c3d10f1906c610681b08eb3169486e473b8b5a0f7c21346f38b16132c2e346c9876a468234fc6bb01ed0c3682a87850f16155418688208ccf0c3c1f285be8cc70f6c8514651878a1abc150887e8c9b16d41f284268c4f156c2b28731234d18960a383dd0649184e395830a8bab0eb42e9c3d7230916fe82f830e8adf0e241bc81f304c9145e031916e89fb1a7c20144a987c61aec3cc44978e8a46fa240c3e50b6a03dc21386b7237d11fe1f2883488db125c2548572842b085488c436d86da0dac2ac40e381c619c2233c04709f910f6238843c88af016c070817b02bd107617181f0870b002c86d437d8f2a081a145c6c10e8e43f2139c3650459096e31a80570d8e454410341bb806a184489741978036) (ReplayFast.packedGroup 6 0x35c405a8899153621f255dc1cd16c52a6e15481cd1b0a0aac60c904f16c5226606b80b51b0a0314922887d039a2d8c8278d4709a6410243ec0b51a31035e05a80d7106734643f0c1c317e11f4e2cc810924f11bbe0a09222849f093c0e681c315dd093e59e81b9179d035e05a8c1503f2361412783e12126035c68c81cd07322d8c6788d690dd61d648488d388dd70f146788d6924f60d1e419875881af093c05a81f921ae419c05c855b1a3207345b189f51b520de46c881e701ad093e05a8c151b0a0afc93e42098cf2366491388a7184907e605a917482730e64198887920e644d206bc379059e1e746d040b5816a035c09c916b06c62a6a09cc0d7016a0ab46b88139068e33fc104904f06c61e8453c81f90d5e0a8c25f85830cee154c88686ed01920da4831420986c645ea0fccbe5037e2aea09cd16b0169035e8a280b583f20d8c1048d7108020a5c05a8c61181206e41e885a916f20eac1fe83d5194e1abc11780b704fa202c45587910e6a498a05ac401052e08240fc8d710f4202d45c581b907a216a458283ab05da0ff462c83d5183a1abc05b891b115222ac82c880b10f209f46128369114e443457e40b5841207e46b880b50272035c1ea921107fa2ec41d586ee81af19e41d187a108020a5c37583ab05da0ff41c087d301ae31ac0858bd721b20bd404790e703d2093a3e9ccad18ee33e445390ef19dd1bae1d187a10c4a035c16ccb3103722ef209cc0b51ae219e41d187a108020a5c10481f9056233fc16c82ed0272035c5d18c9d10f2225c44f90550f861e0439a90a50ec21bac1874139977a31dc09c80b711310b661d187a105b2035c31240b5841207e41e9907f24220eac05a878f97621bbe0dc8b26849f3d2c12740b583f241fc1d583011ae219e43d08401052e08241588625079e1f8492188a9100e21f405a4625974606e458c420983f20d8c1048d72869308bc3e9420987ae0ff41d5834903f248444138d710f4208246568cd3184a189459342099ae21e84200829707ae0ff41d58393069207e441382b10f1e2c1460e8c5b0d5e367445488ab20b21f0c104871901fa310c3b184c30ddd1e3e3d082d901ae2c6465086259c461e3a16cc67919fe1d9c5988c770126161c11782d90fc10d260fc834920fe10041bc82190c4907e60fc8e5e951b2ec40df8a8c95372b540df8c0894f32e8c0df8a78940f2ef40df8a9a83f30f5c6b881f910f6309466b8cd906660e8c15383ab14be298c158834718d6035c656487b86a647e2199ca8d03922c9a0fcd1af0665035e35787670cf208bc0fc87fb10f6476c06b86ec8667281c1b983611ae2299415392870cf20e7c3d0876708020ac494286af0fc208bc19981f91472225c3c74a07a50e35c453286790f420f5c1a3921d08024a1414b83cf045e1f8492188a9100e281a3f0c7a124361f848044a6594ca0724582528795aa07245bc52859632072453c43739662072454d42d9830a0dcc16c819890530ea4880423f873608fc16f82d710514a0e1d69230a5030eb40fa527f872a0b9a93ec0c5248a3faa93dd25b199137be6cc8def18c149e6051819ca4ef0b3c0d85275a35a3682939c261057d49c61cc910ca47748ec66a40b5845e02d2937c3990ef1448e3a0874b0d091516117839b0a89297e1d591228d2f1a5c52f526d8e362fe2930c39f0ef548d61b283b9111248d432c876083630d3c0d851fb813a01b4013516f86660b9a2dbc5b70ae51e2e3f191ad02411df66738d3707721da40c483d714c6427c3f183ff068e038c15882b70ef91bae324916e816b1abc6ce878b04f609f437686eb016a130c8fd52438cf20e8c82c82c10aa21de23f0d09d0cd2490a186c2c309190b0611783a30eca42bc2a282d71b9109e63ef87e10a8a202c160830d04f146be1d583d721eb0d841fe4d5b9b32356c630867b1b05366687a86771b3143d68d78c5e89fb0edc27e4205876e08126d4c20d069a189225acda921ea31fa259c591096a498425941f783ee08b2910d22119f949ae00f8019017949a63389267803a005c06052658e8e4672931c2290ec1498621184d4a4bf0ccc18a525d87520adc8f6525b866233c2193c2d1064d0b9616182e4a4b31e946b9525788d201ea92ac76100ff01fc3b152538a02140c3968174851b0f842f885f70d820a32928c5f10bee1b02927c01d001e02aa09ec01d015504e667e887919f1001609e8005027149361988cfca42f082439a9216a4970e7c4c2524983ee1cca923c74f0ec143d66d482a31a4d07d62c990f4814b07d40528194a48b32543578d70a4871784361508d87ae42328b5c2b707ae0ea48b55241869e0c9a91fc699092d48f622784d48d33165c34c523b866233ea90fd21f045948e6394875ca46f03dc142885ea46b1d3444446998d3248ce39382ee9113165c20183110d0e1a64444523187a60d1c1fd48838e520bba16cc2dd05b2220c125437387360dca917c6750cf6100c5ab4a078d5e246c13e859d140d33fe67f8c77079632a2916c361075a298a915cbb106622ef2914c2bd0ba1489e615833118694896199833719c5488e16781b0a443338c3d78cfaa1db062c3b583e50b6a217c07b8293223238940af80e707221f5e14380888fa70f1c35785a521d90dce3e987d7104220041b9521f8076187a1b9c37305ae092a90ec2b10801)) (q (ReplayFast.packedGroup 6 0x2d20fcc31f03f1097e9128335196d07ee05a80890756298c1a980998c9a0eac53183e50b6a446418e8e2510be03dc0c4876b03f20e443eb825503360a4c8794089816a139412783e50b6a446432680890f06153c2c08099027e03dc31d8e2510be0b6403c807309aa42a40408da10332455c04191bb0bc6065413484471a3207341548b7903f63f7204cc4e5049e02d491b854f0f060f942da9119027e419c07b885f0c9a022412c81f901320edc2aa42598c9a03dc31d85b507ca389442f83af03e6381a04cc0b509ca093c07b864d246e1e0c2a7808910be16d483383e5223204fc0fc855504b2026433785e304be062c3b5825506e61cfc1b282d900f208a40bd84d521521d8c000873309661a1c801869b85ba3cba343c68707e20b7459e8e531a191a1e80086dd1ffd160647f81cd138d15561f2818b0ed6421c6e780730331153e48081cd13911396044925d0169100e00687fc873b003400580be8667007400b80bc832f065c01080bc86071a6c393830a85cf362c2698d471dc506666d08098811302d4044824f0632217c07b87830b6a419c44883e52232193460a81990606184c173916686071e0c1818373066608941b7c365243e1d8a199c365045a1d4c039817b15260ccc7b98f1105c23de2199c36f06650dce59381cd196d0dbe16f82dd1e390cce7e28f171d0a0b8c0498b26863348dc15f427d9bfe02d2044c199016a0f6404488f522f509e6343923e811302d41ec8199075a1dac0c5864d01ee16d4433885f223202243eb839110f607e6073827a811307e404441fb967a1ebc5bb4199833207ec05a876b049e062c32680f70b6a0f9442f9067223204fc3eb827d06b20b9c1818279062b2de40e68d28860730d40e68b0485cf093c1f285b5223204fc42f807305ce073448088ff1b410b9e4e489c71b4109e616c867907461d9405a824f01ee217c44880b30d5a305415f8279167a2c645988d8d0f5e08bc6fe8fc91f460c0c8294279839a024c671827918fd0b6669381cd16ed09f61dd917284f71c54136419983f602d41ec9211033233546128cd70f1e2c9c1538679074603dc2da885f01261ab483380b306be32b420082b118d609e611783c71139066605a83d903f609e46c18b7918c241b415381b91812193407b85b510be1cd43569067223202cc67e81270332329c125d23722350666161839d030a08bc1e3827d20a6201c404854f0faa42bc40b819904960b7418a427998a207ec13d835f08020ac4312822f10fa02d41ec83fd06f20a5c1cf876505260b9c6e38b7115de169c1e6827905b20b0c09985450fbe06a213cc3cd0e9209e4194812703510b9e0dc8bf084f707ec13d867906be10041588297016a0f64908864d01ee16d442f87350d5a419c88c80b3024e0b9c31d831885cf19e41cf876516322cc411783c705860b9c13e8551100e20248579059102e37243bd82df06290c662da839f0b0e024c6c486c5237636cc00685e31d3607fc73882df05ba47cc93042e7878e29e213dc35f08020ac414b839f0eca02d45bb9139194a061407b85b510be08bc35690670166419467d41fb8f0645ec9438a6503f602d41ec85b52232049c42f80b310f60ccc13d9285246e174213dc2a707461d9407b86ad0c9a1cd41178dff06e60b0c1e3905304fa06144048a39102e497a0fdcb7703922b4a0fcc76b06320c741c8828708fd02263b58319063a0e44044847e816b35d405a81fb09ca07e427e88d91ae20aa43d48c1883f302d4272909f011e100c3f180ed19ce19d469b8719101e46b40fd81c303f230546b887a90aaa09ec5c5892d125e2ec41b782e7245509ee40783b903121da41f09087212627d4628827b072e1baa2aac2bf0f5249f2272cabb03f5100e8c581fa84770e7411d42e787b6339c69b8617246a08348c186a5047219a414a427b8fc603fc93a90d68477160486841fb9a3207e62729147016a13948e584e506c607e405a83ad09ca41fc0fd880f19ce19d484f808f0efa33fc200829704761f8c0768d370e32100c173827b19910b9e35787e301fe46b469b8ce70c2e427c4af895d171647ec05b91830d4a313433484bf05cd100e05a81fb1a6e07e42728ce7213e1df43f180ff235a185c4bf897d23f6323c8c186a5097e19a49228d8b05cf134c77e427b87360b0c3b386af045e476c53c87fb0ffe155482a88050e2e1e4413d830705cd08ee6158c77195a2ef4357822f07362d3a0fdc0b509ca07e444c91cb10fa0eb45038a5120fe0b641e587670c4a1abc151822f14f21e3c1aa92110702281c52884030e560c4417b80fd0b2e07ec18784d7047602bc35284c30cd23ae253cc22f05860e6c82980c91f2921f60c2818715dd100e50384030c2608ec057878f1b3621f2528c675245e19ec20181b917c9281e58281b91715226605a85d509cb02d40fc8361075a1d9c20083fd052e0ef41eb83d307aa29e48bd8a071a6e339c46c87e3213e1c6433a84e501da023c44c872b1519226611782c307363e548ed81870ffe294438b916e83f302d41d6876703f241fc67d83cb06c6226254dc59309fd22661d6907f19f610041fe829707ae0f5489c8c07194a339c46c909f101e061c33a8c5f011e3354117887d87360b0c7ca41f9953e2b4c0e4877d16ed02d605a836503f102d605a8d7281af185c39940b581ae) (ReplayFast.packedGroup 6 0x1b1c334909d04b61dc47fe871d1f2e176c4658ee894cb1d5c53287530eae25747fb892f11aa0914532c2251efd24be3ab8ff70c6e113c4974a519ffa11447fb4a1da03211448134a199fee408c7c38f5514323eaa4f2cf6b1e9e279479d4a1982e20c1416f8338940f1c7c2ed8e9693cb00d47ab4985a22e135a4bfc05f21c925f62c590d492bf162c2e5495d9bf64032497c4510e163ff2480cfb108a23eaa47fc1cf15e123a61fe910107b21d4244ec5ab22b1226626084bd1a61220e531830e90fb000482182df200520f600b91b8902f0e9c34383fc9013162427f88078aca172a3fecf8d08a23e1a3f4c3ad06151f561f085b510be446409f8da084f30c6413c864c8f230eb46f146ef87c61e62355c59518890f260c486aa86070edc181433587920cd21a6c34d0ddd043e1ac810e8f1f040c6e247738b121fda20ec03108391c5e1e58c6e85970f141e083bf18f107461d1877681b316e406c411386ba044a080c1010595036606c891903a2238a2cfc5a10b46167c60247158c3a0d02375c3e7072112b60218174893712b424d46e380d206ba36fc29b18751a4614f82a518411a1e1c0837705ed19be00e800f01590396072811c84cb0784132461b8b36082a2c9c3a722a50416082904c84cb07941324581a25e460a165c4e3059515be2b78afb053e2bda2b7c2a505362c3a225c04d026e112c30e82fa8aab166c84f80830f9d153e1d88dd905f20bdc0f08104842b190c03382148a2f025456e44e582ea00442fe44b59712300c33e8be285970b2c6ea41dd8bc20772258c1d9039e2cca24dc6191a81125604b809315cd123614d8c7c888f0ec40c490871b2e0e42219c2a5053e2df21fcc5b9148d0f7e00a8d3a86df08bc24643358b4e04cc0d4431da3b61fa448d43198b26220a173c377084d06d60c5828303690a1e69b869119cd026604c8a5e84fb246c848898484bf42443bc41fb8c2e33a43504089811207ec68c82a91ae108261ec887a832f1654474416187564832073d26b032e17f205ac06102b5022605a808902c208240738a4706ca01e412f84d5215234641f88fbe84bf13548548fdc84b3186c0ff4209875647b20b0c0e703f6058412f8a4705ce039c1048a4706ca0a1c05a82ab01120c6412c8229066a229c18e827d019231440688d1903863024915867920063a74253900884fb01e426a827c863b16641f183f9063a159c20f43359bde351c26986a7207d0c663a2873f07c61dac6fc831884b3039c1438d190386096218ec07906ca1354036915b0ec6067441e84b0863306241dc859b1a6e1c9c8438889110209ec071801d001e468212fc16103f6097c0738a4705cf0d94931425f81ce362c05a874701ce0a1c5238365057e0224827822900f20b9c18784d704be130c77f851720d236e2173c2bf011223640738287148e0d94865904f00f20c3c26b84c305ce030c7718ef907e21b746908d0d1df6105c33486a10c323bb2173c0c3061e135c2618efd0daa3be2143cd270386301a141c1f9072109f68548efe84bf338c0e18bbc84b31ebc6044255866642820b0c1fb01ce02d41ef8749110e0d3c0b082832482079c16887610cba2a2c104c92f038627220b0c0e7016a221c1fc874902c20d3c0fd8089057e362c1da88d922da413c13082e71a8e134c77f8efb07e2349c7028d2883f7022405a819987560f6487a40e7816a0f942da911910be022416c81fb14be03dc32681890ed6082425a8c150d7a0a1c1da904f210e0e440fc80e7022a15bc0cc85e70d41082605a876b011216d407b86ad05b207ec52f833510be0f9488c818904be111c12a81fb04be0d947e480b5011216d407b82d914be217c13e889107ca4464326818903f209641da836f0cca197484e831d1fd248ec104924d19ad097e0fd8255016a1dac04485b501ee1ab416c8a5f066a09f412f8319086512461ad8dec86330f942da9119052638940af80e10046193439f80f70ed62a2c60c865d0b323f8c0ce83190921097e69381d315a5095605a876b011216d407b86ad05b207ec52f833510be0f9488c818904aa097c223cbd7076201cc04190870101097e12a8365011207ec52f80b505b209f491085b501ee217c44883e5223219340c481f904b20ed41b786650cba1d4c84e825f063a48ec3d7833119ad0c7605a80f701120b6484e81fb14be349c6948d070412130c8a8425f816a022416c81fb0ee63f0c6c186e32415096642f83e50b6a03dc3b58391050e36b212ac0b507ca0a4c3b580890b6a09f488c8e250312057c0738255076a0e441188dac84ab02d41f285b522320a4c13e8e2502be03840748023011207ec52f82d9221e0c74326873f0ed603dc356833510be224487683b104aa111c35e8a8b0cba074c693825904be14c43aa8cc11a41111e21980b48633126c24a8fe90dbe3f7216cc3e503121dac1dc90871dad097e3538def09a6351c7ed4259845a44c47e0425584be443a0fdc1fb052e02d407b86ad07ca16d4044876b05b20c6488c88d9076a095419a825886e70284084819a866b279450e8a1913920cd49384259a46e0f942da911910be03dc326855504b207e219aca1d14321ebc4e442d9816a0f942da80890ed60b64712911904aa0c7e1f28dff0526057a12ac3b50312039c070825503350c766be8d230f5e35fa16cc1fb0632))) (q (q (ReplayFast.packedGroup 6 0x86e26584cd0d9a086c7408e471ce201fc02686051d49086e3668601043639ec720807f809e01fa10dc601099a1b340678e3b1c92015c01783f3061e20d40d5c29b185901fe138802e80a3133442a84cb015e019c37b86f50d9a07b410b807f035601440678e3880a318a405786070c9e21ac8998c3f048a391c02891fc8357085c7578e6b032b091461f407f88b2117474f803d02ea187410d876280cf1be426688551d12116437c84cd10aa3a2436684cb0dee1bd47478601032a39d40f68e3d00a206ac31f86290d9a192c4359133087618c42848e9100ce086c19186bb00fd07b602e88910512030c8818f38835718a40d54195832a2154744862b03da015c2dc864b10d644cc22680550c62142472d8e91061e16bc12185cb0b12091c03d83ef02ca05ec743846b1c99091e006889284870c3c33385bf06420f8436541ed80b606ae72d91a500a9065642a84591d1104ee1ef8d8880a70474908812280930eac0cd402f8c560df2016c3a905760ffa015c3b30b1a43da014c5af07ae4462002c2070ea6113c0028029044a08a410e8fab1f723dc47d18901006a0b7c7ab81350fda3d0487881711cd900a63a98757040e00140158229005240647e8802d1de209c40bc9023044a3e1c16f802f12fe4052017c8b50e3a1fd2016d023089e18e480a822500b21ff416f802d005e01ec024850b060a3d52024cfd1204610040bd83ed0a0a0bec79384ef196900be811803900e6141417d8ad11e4d00b60b2817700f600e4793402b8ea6081c3308005089e114401581350a2a40dc112860d09d61ff401a8f570fde43a44598420805700b4112802a805b1d4c10380050eae00a4228903712fe410a015c207000a1144275802d0ffa3d6c16f802a805b113c31b870a8053113c25b8515044a087416981350a1200a422d90231f0e28647aa881b060a014c0b89197027641ea014c45b1f5500160028029005a115421e821d1f6100b610e8fb2805300a4002840d0cc2113c103865d0eae1d4c31b843d007a0894114883123aa13a4016802f2086000443e90271fba012427a802b1ebe06ac3a087470a3e13ec236849908f240fc0ca85fd0d8209144b086d3208100ae0b8802a8357115c18081790a1501268218f2f02ee1eec20e402f800a10f4418865d089e00f48ea859109d208a411280290cc2081c3a98455206e0b8c7c682df0c1e06ac3f387ed0d8e221438f85db1d2e3d6c024851f005e4172024c455089e3e3481b82df0c1e06ac3f690f100923cac0bb8e6c8093113c7c682df0c1e06ac01e91d509d2012401741ab83da3c4c1228eb30bae40ca024c7e70fda1b1c442871f0bb63a5c4658f5b1dee06ac0d0402f889e00f48ea84f51f1a00b427d846d093240cc0ca86e7048a314a016ce1f08aa3862015c3050672206c01586c70bb100ae40e881b22ba1b1c5034029800a103422782070cba1d5c3a9863706fe1db43b78e331c4217f422a81e103c643ac70d8ddd1bca0b4c09a82df0e9e372c1828988800b1034330844f0cba18dc7c780050c7200a4015838706fe1db41c7876f1b760a2c2fe84e51c5e07840f1849f04d637746f282951c56092413b893e805700147c7802b0452017c017402b889e00140158005089e18dc1c24029800a3e3c01484631d0500a67c78207089e001409a8e6702e236943a98ec71b4e0c140158029009241ec739402b805619743a9863723aa05d424e849309f61112015c51b21f900167c7844f040e19743a9821d007a0894114838b1062475423e84e9000a3b1c7598e731d263b0c74182df0c1e09140f687e70fd61fb43638877110a22d438f85dd054619fa002c65d089e00f48ea84e9106211f41c5822504521d4c103821d000a3ee47d18f711f6e0b7c307824303de1fac3f6887721e22214065871f1dba177402c867f00f60594154833c800b081c0bc865d089e00f48ea84e91f1e0e2c1128229032a081c3ab8543005a00ac12d8f9b1ef63c5412380051e7605ec20083ed14b5150e32e844f007a47547c7838b044a08a43a982070a861f0406a8fec8f83065416f8f5720f61fb418290f1067a1f047f48f490492016c03d81130a56073457c47c185be3d5c3ddc7ed0e3b43c473645438cba113c01e91d509d220c424e8f8f071608941148195040e1d4c12d8f9d1f363dec12380cb000a3b6479d805900f6044c0bd8f15033a0b840c98af88a17449c28540058a221eec18287f5222643c486f8005111a071c2a145158a2a409c22d90148c6b3f642288fd08a2b10dc22a8a1c85c710f47ec425b887a3e32103c2e304b61d5c32e8661007a113c8ea8175087a0894114821d1ffa3dfc7e48fa508aa015c31a900307163e3c24990091d3a07bc3f386c7040e232c1378ee909661dcc061447180b201ea171c75704b610f47fe865d0ea64034238871d007a08747d280570c6a0b8c7a780551086211c0b2851500f608a402c82071f9209c477442e38cba096c3ab803d08e247543a9900d00b601ec11282290cc205ec7bf81131f923c8420082e319860aa46574445a0ba111238ec4e909de47540238f2084b71d5c12d82291f91113631a914884b71d5c4978753201a3fdc306895d0cba18dc5329009044a3dfc01a913b106e20ec41f86c7110a1f043328661043a23547d2823d04b6402c2268f831ffa014c09a89e484b7) (ReplayFast.packedGroup 6 0x16241d3801a8027065c2c68a010376065c2c6858f0b9e01fc009858906c2179c2fc81a50f420084471890b0ec606fc1ec8733242222e2010c5e70bf206e40e488bf127a151c00dc7330ec5004e0d2801b004202fc5008013004202ac0f48677124606e447b41978b960d842d685ab0bde17e40cb83ad07fa0f4c3bf41978b960d842d685ab032e28042f785f90ec223a41d589fb0f4224f40dc890a832f28040dd85f50bce1a8401085cb00360d8405f85ab0bde004c2fc876111d20ea4056819703d33b0c0648f088377173c2638066834b24cc0dc8904832f065c4f3867d12c5065e33b867912a103662d5852480cf276c012c01b0026113c03d8067004a02f6114911a804b0364206840f082a009422884591c12019c00d802106be451c20082b1032e16ac4138411017a163c77791b301923a8a0cbc02508a2103422c80d900ce0d7c200821f1f0a0df48a385ef0bf2065c297850f0a2240747a9817b083a3c9416e88e9074e264a0cbc40d004a114422c80670bde17e44ad876111d20eac8d988fd01263a8a06cc067089e036465f801b002601ea06cd23d01b1034e1eb871080ff17d42f384a3048d00961c289b9004a08a403f4067870a26e2012c385089e103c00d8013081a0094808807b02ca019c113821f04320df47c08fa7157e3c8c0bd8f5110d20c144454067881a103c0128fcb00fe03540338e9e80ff004c227801b223601ea033c38501b2103420780252022006c009802100ce272480a86e9019e273c77584cb0349019e1c28013089e006c03d840d0a6614e44e189bf032e073c4794025889e006c009807b081e11740128f8b08ba0e142f3840f0026085c10f806703fe01fc4a580d3114e46cc47980931d59034e4a5840f002600844d980ad012e3ab203fc40f1fa63ebc1d3908d1956103c00d8021017a0c6c7794067881e11747e98faf00ce0ea4846807f019e3bca03fc01b1b55019e207845d00ce03547564067870a103c22e83651ff610342098067014e01fc79490c309da26fa03fc8f3081e05ec7ac80d3039e0c1448c89c92206267a033c385002610342098021136602ac20b86ab137d0096207845d06ca3fec70a840d082a03641c280130042184401a80251f5e08647e981e900fe3ab4033823d03761fbc87481ef136602ac20b90cb137d07be23e80a7094a108406984110a7224642d789c880cf103c009802100ce252a0f4c40f08ba0d947fd802503d23eba033c24500ce02b20f4c219080101fe207821901aa3f4a012c201006a18440f48385081e0cbc01287ed0fde43c4874807f084208b423e840f08ba03642278013004207bc81484851d5a02b415c898483df036422786fd130901fe0b2845d09da0cec794830502f63d62012c32f040200d4308840f08ba03642fa8025002606ec03f8f5703e208f4794902d05aa0c847e9828b1d5a07bc81486fd229e427c1388122851703642f380130bf20084056828b01510c860f48b4a81b3103c06c832108a2117422d902481b308ac1148385089e006c009807b02ca173c20080d8870b103c1c2822704561114226845108ba0fcc7e9444d881e1034226845907e63f2a226c3f31f991116206844c870b103c2068385088a0fb431a8229089b11342288459203d1136207840d202a11748184445881e1034528443d8b5e10ee2c785ca883b10342098860870b103c1f8837d04520e141f98fbc870b0df4114840d08a20fcc7dd437d881a0df422884591fe50df6207840d1ff611747f843399fa611747e54321881e1034190901108be403a190c45908aa405a171c3e121250b4e2ad904c851704342538ce70e650a261d491c084e31ca420684131535036620684131392232429985390b86270c4df80052076065c06c424f894e098405642478b1a1a820d2c1a50155090e2c391a9018d086e1f0911882e7064c0b9800283db19a4336829083b717842f586a483570eac8ee41a58b1e1fdc8ad4181874619e42bc877880ff0b7401881f1031e182c808838b2051019e253902880af1e4c36040338b1a00ca02ac4651071014642d913a80771a3c1274033875a0c42017c4cb0df21bdc057802f0066391405780cf1d1900ce37b802f099602bc26688551d5a1be474686f51d7e16e402c81ed043639fc751860908a200cc1228e6f0076088c03d8e9902ca47142358e6102f63952019c451187d00be26580af00ce1bdc37a86f9099a1b342dc885500a201fc02c821b048e00bc7618e811d4a18140c0402f815e091c02c821b0c0206947598e831d5218a402b802f0c9e09bc436886b018242c4899800d00f600cc02a8e5902f6399a0d2c601015e091c02c821b0b72060473d82430c5239a41f9830f0076192c0d2807b044621bc43881651cee100431e88b121e2437c2a481db067a30b468083a10f6d060602c80af0c56193c436886b10de21c485888b121e2437c13881ab1d3e00cc7288039030201ea0d5c6c700b2224c45a800d00f60d7c0d542718d8e02bc2008271116a06ae1f981aa84e33a541f98179067a1edc6168d0116660e842a4424780b2086c123425b807608b2123c45908ba3a7a10dc04d007a05d41f7807b0c3a16241168181032b201c281407f80a2133442a84cb015e019c37a807f019e1164720407f899602bc26686cd0436181c121807f032a391a121c1951d01)) (q (ReplayFast.packedGroup 6 0x158c16a811323aa0c1c2a7868705f605ec192850d0612081c0028f7b1fda41e47e8430783c607843a98fa31ef63f247f78fd1060e184401a8f748ac7174401184eb06ca06cc33081d9011114360e688ec89d713ac1ad866c89d7174401181d303b223720d1c59b03450c4e38889cb054e251a184c4eb0612158c7a1430986260c247cf44eb9f8e0c247a342cb8f42246a0e8c5790f46074205fc3d7075a421a02bc5e90bf602fc02b802305961ccc008801906c203f403d437186c203f2165c057217616bc46781bf12490a3644f88a310021f1c8df837107e909967d68011003201ea091c0570c8d008e02b8123004616bc32340238b1e43540c480570022008c2fd90bb0b9a04843e88267209a0dfc1da910b0ae5048e02b826502462312132c1d3039223ba091c1cd116d02b6056812313f902b64e889cb0f42274a02bc0bf0e1e02b402b8265143e1ea45119213039a241a132c057015a1c3c0e6868280af1c3c0e6870f0d7e099402b80ad017e0e64146858f209e09048d182970556070c4988911123e477c49c428d83862382132c057015a1c3c1b280bf0bee17c42f4801122061c241328999143e19fc4d38983072a0cc416183bf07ea20bc40881cd120e163c82790cb076a468c1a08a0d209a288c36180ed0d5e49fc2758ff484cb1c3c0e6870f073202b402b870922061b9c132829711f2163c286904f2196468c25b828d134a25c44d091c913510a361468997130204e4504428d85960e64355864f07ea0cc44b791c9131909960568057017e23e4120c5f70bd2413c1da86a104c9015e056870f06ca02fc2fb85e90d46015c38881cd0c5616bc88186b504820a3421d88ec851b02fc35a85f70bd21a8c2f88fc90d260cc41468997133625bc4a186c30d5e19e47f24241984e07844cc8965134e0efc19882c31f863dcc1fa8de71bd6090489b46b58b5e1a0c35a4711854a0aa44b04057815a1b9c02b82be8c9f266c32789a9077e0fd2315c1c31249015e11480ad06ca02fc2fb85f10bd2078c0f280190bf6007c3b187610e6616243b991ef2176468c02b862b0ea102b63878365017e17a42fd8661015a1d8c399877303860734470470f8dce26d2384c2ab051a01e460946e786ca02fc2f485fb223608a43b1873305da1dcc49281b911f11b2e36081b9126a1b2633c890c8d83241c33c88e48d7f02fc4fe46b58876241a355c82f20b227ac43c898e815b02fc2f480110bf6007c33085cf03661d8c26582b90e6602b429546938bd6484c475833111d91a162c491a28d071ebc0919213120519fe14b82a90c96287a336c011003247840d946678be2006426690da82471e943d78a20817f16340f18019003e048c1dc8ce70cea19b43fb91a30b96173c8b6859d096e129c33380bf0f9e494446c828f223619fc49889391222194448a467f8772163400f87cf11b2446c0e189b48cdb048c69e80230f15199e008801f233e378c05641238246199c33681b7119d19b609188b7037e199a325c6610365048e33381230f72192a091c58d21aa1fdc8d183650245199e2c687f71249193e4e983311351048e2f880110032008c2fd81630ea2060c91c81228c97070c0dc88ee8c7f16c4932463d898e173a31cc1890ed20ee484346378022007c054889b015918d616e912b02ee3dba318c377064918ae05f83db0529107e340862b083e156c2b390b306f60cb2315c377070642cc2af832c8687152442f430b812e025458540ab802a002c055404d8616013408942f985920d0c17c460fa1761cca306c3e10ff106962da81a48c171d1435f86ee8c130a6489a46018756163c84486012099150e82f8e250a85181e27181510a4d18060148013106917f61ae81828bf319d464345f58b5a0312184c309060a3e822b1cf47060e3cf2037c07500de009a188c3110ab6158c2139087092d004e041803f002517be82f837722d90ede1db8205060642cc344849c8bd71d2439d44f38e1e13cc399420b8086126c1a0861d0415004e009906084f3004c13c45e780261f52082c0130209153e009854e8bbb004c6ec44478026111a0a7c013029d020600980808bb7004c89145d980262222109c0130425175e0098a8a8b7f004c3914549802636822a3c01311010e36009838c8903004c240454380261e5224bc013092d147e00986c88a37004c342451580261ad2281c01312e913ee009896689eb004c384415580260552277c013218913960098cea894b004c8c944a380261a0a24fc01322ad127600985fc804f004c01344998b621d1c2164493807a0fba23cc49f103d11b602f807a88d735bc64986af1ad5118e01c805b02f601ea1c4c38906f60bd2226c00f231911162d6842c883b16d488a441585460f3c88f4413856e4232208c5a11235103e1d48caa881b0f5c016431786ae3562012c3170721004e012801313ea075446943858cf6253a1becdf90f150cee1ec8c288643131444c431b87ca0a4a185c73112f50a2e34a8ce684e31a4c67341f18b360ee46738de303e1091e1db8695061508061db910483e31a543e741ef8d2a321a0d1c3b9034506ee1f29092834b0f946c44197873246d203fc39f210621e2033c3d723e90096012807913b500863fb830e8027019c3328067002626e40e9807911a5004e1b091e706c2179c2fc80130b5e0f5c2e583fd0b1a) (ReplayFast.packedGroup 6 0x102c2048185012a146a2acc9e305da2332281c4050812160c8d491d2891f16ac21d8549136e140c2d5897d0be223ec0c281c9037217dc04a8767080a102c204848f0ab2173c39c84b70911123e24785d68bef248441388cc8a0715242fb867f1212140c0dc8827127517de47889d5039206e446381bb122d17c62ba85ca8a07140c48445c98ce617222f4c6332361179e0918027085614022a7c72103c515262a4854e8bb7162c3fb45d980d2436a29ec5d90a7a14dc50245d991ae14bc46d45d78b52249a2dfc58d0b951556297830e8a9f070c49344fba13e19bc1be446d807a11b2121c4fb048615260e6843d11f513ee27d89268a870a7c89a448f904e23421b8d1d30cfa227c39c848e8487173c27d84b7098e13341b88243124e147e2c687f68487090c4db45038392237a121c405081227fc50189e113f2249c3d08677088e090c47d4371899a131c25b84fb080a102428189b713fe27844fc89270b0619dc223848711f61ce41d2889f21ba1c641b84503886226da27dc50309f6210450145039f5a140c27d89f90a3e06fc468451f8b1a070c4db87b92396268c2e589790b561abc45689ee8a0713ec05b8979037e23448e585028a373e2424444fb9f5a27fc0e1863d09f5140e0e189b689f713ec28189e1097e27e2281c51b13c113ee281921309f5146e3b28187080a102c20485830c66212424384890cee023c4e6908f09f514562c590cc8a1b19dc50545038b52280a27dc1b911f513d633b80c689df16cc8ac44eb992e02dc5f944e5855e078c6ef411d857207cc701403f807e04f408e44a58556198a251c3b90aa9127633a8ce6892f0ed48b640bb85864262008c0110175004e008801280df004403743b780220eda1a1c011068512060088542888f00443004279802209e21abc0110bcd041600881048103004404043138022176a184c0110bb1084e008821284cb00442eb4241802216fa103c0110a9107a60088480824b004409241e78022125a0f2c0110a35078e008851483c3004428141b3802213ea0aac01109e9053e008815482470044277411380221392073c011094902fe00884a2815b004428f406b80221272013c011004d015e2ad9118803305ac0bb8f42802302b407380bf002201ac2dc80190226461a008c0bf01ce048c00880570a9e2ab4336412380d6271c00c811300d6461a00cc06b0022090400c81b28227004410340e7861202b64da806b80221742011c22f212d00662fb85f10bd217ec00c89c714361ebc50b401f8b561bca00cc01913961eb44e840198f621ecc50f401180320af40f389f10032099402b8aad061223bc00c85e9002207840898fad0b9e26ec8ea89ab09961bfc33389af23a2105c04a8ea308b23a7a00cc9f7003202fc4fe401980d613ac05f806b0032007c2fb85e903120ed482786a1004602240ec8089135e19dc715850d210d008e02b8aad087a191a00fc7af1369006603580bf0022079400c801f057e039c0f481e3128e19e401180ad0ed60f8c91b84470245008e2f485f70d4638ac011801103ca006400f814f088e0f8432341e38f5e0c4c33c81e300450c4e2f485f70d4638ac0e181d3004600440f28019003e053c22383e1117507a6035808903cf07644da41e3829e074c46040e789d601ae05f806b01ce0ac41d483ab0bd217dc3518011003e02a400c80c10ebe02243d681e9039e1b02073c0bf00d60ea41d583a7056217a42fb86a30022007c05485f10bf6039c0f187ad00ae02220f1c6cb03d101ae05f85f70be217a40f18357056201ac31c90870d860adc35181e7122224e4713890c83cf15a4189406b817e17dc2f481e700d60adc35141e78316079c1abc1e307fa07141ab808883cf0adc36441e38bf617a42fb83d70be20f5407383d90bf2078c05f82b70d46079c49c8911121a1abc33c904a83cf25dc05b8f0b1e121abc33c896883c702fc2fb85f10bd217ec0f381e10f421eb4044835707fa0ef41e983d907ae0f544d489390c56039c0c380b700ae0bdc38c8731141e15fc15b87650bee17a40f186a312d20e8c33c822f0ef63b9476d9075112d0d5e1ab8056829f0ec4085863717ad02ee05d80b9004e053c93b42d385a64462355c74305a20ca234bc65d2429122e33e848a800b1d7400287628d270abc842461b8772186a303c00f0016057a1a2c7ab0f462aa2109c3450425090605f824080cf0e9c03344118f4e10421c6c5b30c0d09261c1838c83031eb40c0423f849208fa092c76902490b0614e82c08d0f0a74921434987360d22109c3db042504161d881048d070e8c4aa438f86a2491a1c6c38f071919fe1ec82928c9f36cc295464b84621a5a31cc1e503ce1dac1ec83908c57260c4c087a1130d17e62fb85f107b245a22a7c35b00ad14362fc850c817f153c05f45f9939613141f083e50c55153e2a781d913e1033619882c324fd02fe4da92290a9e02fc066863901120f541ec83bd0b36071449c89111262168435787a7098a0a8c2fc887e819b02fc2a780cd017e073c0e288e08c57274c4b989cb0ac7168420a454f8056015a05fc18b0ed202fa286c50d122a0764496450d838a070c4e344eb861226d2192c7a30eb10c4e00f8d888613073447c43078b5a31c2103c3650c9506ce2e885e903c6004400c81e703c2007c275816506ca06cc33086650626))))) (q (q (q (ReplayFast.packedGroup 6 0x19041684047808e073c12142d1a17a441c032847e83bf0b440ef43718ed2449430983b30e5615742ad868d0d020c440f38381085e10b435b80e686db19843b1436b824a15cc1a0c66b21650bee0a4863e85cf0f5c2d9860101a506160368026822f052c0514047830a011c4f940c1840e417a023c8fb022e0bec08b83870182045c4ff804705ce0714187853912510b9e3f180ff235a427c84d8083004e019417340478182045c4ff840506821f8c84f80ff05ce110421f80a30226120402385c320310d060c287e3213e03fc1738441087e028c08984d285f70dfc46842e799ce1014203909f0936170c80a40a3813a028c0134117818227fc08b91bd11a1045e940853c820f067c1bb90928183030408b810705ce0bec29d8535142219fc50242fb91be235c33f852d11b50b9e08382e711be231c46b852d11b60c6c0e388bc85cf14ec31541078b861dc408383ab0232101420385c105ce237c33f88db01324404299830f117a230c0ae81331eaa3d6c2308f5e85cf14fc29a81c105ce24ac33f893a85cf119c17341078ee20bec29f853503ae07044d689c1020e245a17dc1d9118d0b9e4ef81071429045e0ec85790812102c3b285bb01820bec44b8633030e0b9c08b82ed0a560d044d889170fa6161217dc2e70b8615e417d82ed033e04341c987770e32370c0ec89b1138225b429989ac868307644ea42fb85ce076408b42e78b82170c2dd85790eca1014205840908fa140c1b686750cee121c27982e70c662124244808f0a562f5c310837109de14b443c8995128a0a4c1da8de885cf13cc2dd85c30b82121c2bc836d0cee19d4281847d030e14342d18559030e143431085c30852010c04d83410c2a0b9c2a4892885cf15e42e1836b0eee1c64296887905ce042c17d45a392ae25ac487852d03762562286d0cb05da07644a444f38b76170c2e085790eca1014205840909e6023c24488490a1a18ca2acca11127614b443c8a150bf22672286c4051c1d13ce2dd85c30b82121c2bc836d0cee140c2958bd706e213bc2968879132a06ec27944ef8a56255c50582890bad121e2bc836d0cee19d4281847d0eca10142058409112e227c31987390912023c2958bd706e2383c214c52b0c4210a21b8ca11133a0dc44b5442997ae061c2bc8429090e243c4898371876a47ac1b844878a5a0f948498995142607a438d861d1c6110a6295895712520ed4135825d033608cc084808085f70d7417d4371880a102c38d8879227e13c2173c9950e8e1d6a08bc11706e206ec17385a30cfe245a173c1bb0b6215e43b284050816102433f89bd1362245c2cc88a7030e262c31987470e36214427880ed05ce41321b8c9e913aa28442cc90ad0a72215c04e842913bd045e08b833b142a14b450840c181820dc21c3c9ef0a5a27b21b8c9ef06e20e1c29685350f4616842bc85c1090e0764277448785da1564243850d06d913be4de89b12196140c4a4448785da1564281915512ad0e1e29a88d086e327bc296853503b207142438387122e0dc417688bc890f42b442589bd021a231a1c3c9ef0a6a14cc29681d911a20274051859901020e1c4ee811710ae10a607f806e870f0bb40cf810d135a0ddc70e915e86db10142058409090e1ce444f836d0ef10dc6495852d1251045e4e0852d1379030608b87a30b4215e43b2840b081203040cf8dc306ee0e4c38c9093070e1dda060c1170f4616844f68371104e0524849909b06ee0ef41f085f908520194060808322da157481d87350f1a22a482c84ee88531e8c2d085290e6a1e34454905910f207644c543718a7205943d18429021604044538bd7011e0dc41aa8183029a00dc013809b038a10142fb890f097a122a1b8c101038a24745eb808f114e15e41b8809b00dd0e1e1c3889689e7071448944298f4616842bc87650852225c277c879132110a62058409070f18cc0c38926822f234429f853b022e27b21bfc53b13d9045e0e081170be2249a08bc7710c5a041c0eb89ac820f16cc08c84db0b2a0624083905d209a14040ce872d06ee0dfc21484f32232021c0a741078b66136c0838117070e25340a78027088213ba1c3c5b309b616540c481af20be17bc0a7838723e118b60eb89168a0719f4281462b83ae26f230dc5b301a60f5c84f87e30c03004c88c45ff9b6642b22fdc2bb14bd17e60a4810b0bf917c62d9820a8bd31adc24c45d783b226f21b8c4050812245c48789210f620dc202bc08100ad06b60cf87d30a560de404e878f0102009c1bb80590359161e1f082070359161604e854981020972240c4c513f1119e2da820b87560f5c24040478772166c10581a3008e119c1a086190c35015e1eb805710ad14f60eb89b6891f019c04c424393e606162478185048614bc4ec451b8ce6173a0c2c18513da1a1450141858a92146c0c282ed13d906160c288fa8a37123c12188d10a6e2762247c48f13dd061624781850b3a169485d8a04830b14f42a485cf06c616144f6876704864a0428d85d707a227fc0c28767081610242c385ff0c5a22a445092170f19175e0c2840b0812247449b80050b0e1c642f4451b896e1d9c4ff87a113f2132c28d89e08b0b16bc3b3848f0b9e42ec3fb84b7140a162c2d2851b13c514f624782430b0a14f44ee4585a17616bc49381b711a1146e2c2851a8a9315244db451b880a) (q (ReplayFast.packedGroup 6 0x62c2d98157083e0ed4827802d07c208c482f91190172004c0a780a1022a066c24b80450ac2098c1358391055e4144835402d89620f5c413841f0c360ed40ea82e907fa00b40a8809905d70bac56c87ad15b50bae3d187a715ad0ba60ea84b105d2209c33f8aca85d3075425882eb083d05462d983d722320544712818b022a127c6d990ab0092158417442eb8b4216cc1eb911902a2389406988270c36413c1da818b0bf62b2427d8115093e36cc85580490ac20e44175905b0cea29d479f8415158d13ee413904f09f62a1c547805714d913ee4138a750b66082c413904f09f62adc02b8acc89f7209c43c889720aa13be2088ac689cb026c046855f092d12c68bc84b1083d0e363d18d1c80cb0dcc84d81490a520e3481d80650aba009c041849689630dcc84d81490b660d946f9805901fe01e40138083092e157429290b50a4d12261da8dd2890f073c214c1d51469107e8b58a2f03b2073c03c84b1083e14e459c441f829216cc8ac90b52339101e0e78b3687db073c0f7c1d9166d021e023859b061207bc8558c871a6e1f8c07f82ed07da06243b4911b06761c84133840703e21bf404385cf0b6d101e0f78047061234dc390911b11b20cec2cd8c87075a41fc20281db0ea2101c205c5cf081342942684407808e0c240f7859b190e101447a83d5067619d41f68089080e071420444058fc603fc2cd849b215507be023859b061210143c881ef04d9101602383091bf24a043c5859b190e42ac205866f094e0fb420285cf0111102e184804704c3166c8558c8704c2174200bc01700160482071c59b01c510262cf8c01174230143d38414880f13bc2148d7c87db011c3be83098612122468b43098816147c02342739d7a3ae43c48eba848f1a5412383030e421392107c2b3041e09ca183c6bb083e31c42ad84a90e8a1cfc18380e72465079e18181e6860f079c377426d9a7a13ea0f2c0a1004d078618180f703c21932071c23907c60ee40c487691bf2079469b8ce70e421c9c0ed82650a8e221c071826d0cde068a0f2c3b91a6e1a64184872103c908e618183b7040a079613287450ddd078639f826483bb1c4c0748266823b209435d83e30cc2275c3cc873f03c9011e0238297090e16ec08e911b052e0fb420383070cc20d9420487e50ec61d8439781e103c61c1426586a903ba08e43a883db23d1102633083650fca1d8c2048760891b190c3a844078ab214f21f6c4070b4504760238297090e446c246811d0b76011c2438d1701aa0fcc0e681c307da173c265853515da18341b2807322c23a7229ac06d0159047602385350b760a5c24385490b8604740dc81cd17990476881877306ca19843b0811d0ec61f949248e028b872cec14f8b168a93152468b45bb8816121c5a480468b47306c14f8c328b0b0f8411883b506e60b4c2c38207010238a482f42d3827e03fc169448d808e123468b4559854a0a9c692453d98660aa462e45358a6a31f41548ca28a6b0a7c1518d24896b0f5c614446b8b16468a023c0471ad9118602d8162808f1564023848703230ac488d404788d6011c0dc8bee808f011c2ed819088270ea4209419188d6064402384870ab2173c1b1911b0a7a0aec37c86fd0dfe02bc29a854d0ec61d843f285850186118472381b9096916162d7910300ce1d442f0860e8a7b011c243853b8b9e11fe03c84d088d7121c2ac846b07aa30a45b0446b808e121c2ac847f0bb6162c2e7911b2346132c27c80c308c211ac785853b16ea1e845b9453ba11e14f4870447f808e121c2ac85850a762d8488d83630b9e0bb41d590e10212030c23085a323ce11fa2d1c4f91e1611ac7d686ff11060fbc782845d1de114ee2d7844707ae2c5c5aa9185217648441d48b6b164a14ec5814585a4262d822accd17039a345c0238b610a9310f424440479ad2073c5b0848708160fa462380468a1b161c2b280ff1099102e6b481d91a2d0dce1da8372808f345c0238d68863b3d2c3df4047839e2d840e28047090e0cec2058c050f461434856808f197e0c7229fc599215a215c29ec0ff093701b4051440b8756174c2434047890e011c5d0904f17c60cec602805722aa300202bc7a3097a19dc2b14047890e413c02b82ed067617ec2058047191a35546a78d57198e0ece208909110f1015e24d8bd70216026c02b404788d6324c6b58d6f079e0eca004c009008d07de15c81f688c311845f7453b8e36200a29ac535012e025458145359896024c5aa450d97422f8c3e68b888a071b143cf44f38f5a0222277c4c51aa5126e08480a10091121e2438ac2891b0aa46b5448983862fba243c1d30859011e02385de8013011c004442d958610b4243447f88fe35aa243c1c916c1120607780f119a10da62bf871b24c10d9e3578677097e0a8c3ec86ed06d20d9c8314467853608bc341442d885a119a23fc7a11add119e0df8bee863b30146008ba117121e841d1867923b60c74400854b113e1de2230c0b7192510b621684471a2d1106157864a887f081c8d3442d885a35a2217c2b514bd10b60ea8ac28853131425e8d5488171e8c3d68d808813487c321820d0ea1101e152848c880b07140ea8a4e876716843d6920887270f843069119027e081a009c7e30026427a1c3c59b03dd0476330811d0ec10dfe88d86fd0b9d0b462c584cb22c90a460f182908487) (ReplayFast.packedGroup 6 0x160c33b813b159e28fc3448a90827716bc1eb8e250052111c2a6911d063e493c09d82ad246e099435386391d1e197476186e91d7d09ce321866704e609b41048677146a15f40dc8a450d130254341c71b24c208ee3e2823a8cdb0ab4334c6a7015e18e476144098c8e29da136ca55037228f2130c51f04c229240dc8a33250243848d6851f14922ae455e8033075a1cac13691010f16463c46c82ad152a0ccc5398133016e0a8c76742618e0e0982139ca4d037228da130c51f075a440413080330e42431c218866706ea185c0ed86a5015e18e43a88669097e10241394667947e06e452b426184c209b21d0ca5d156628c455783a1150916a654e8a5915322a041d08a2c89eb199c51a44bb949618dc2d4920f1152416425d84f48cd70e7c1d28a2a8ccf29841d08a888cc7163c86a427f95422b14860843d04fd192e8cf826c8bf7388c8e9413b8b5e09741f285eb063604ea2a5c4bf0a9502468ed80910bf5191e2c1867706ce03242a942b5856a1742321d21315950c9e1ed820d069e06cc193439d873a11c2320ca252146290a2a5c4150a96154a31fc2a30a9229c231cc097012a289a31bc6af14e918b65648aa10f5e2b1a222c74708890c1e2c183068c372cd43d98b588bef0d844334303825e04b45dc423581e22c840798b5281e303bc0788cc483c32cfc3d68b40836b03dc326863b0b6a0eb43b483d7031637fc18181e703c246ec11a8dcf0fd249a40da45b3875643d22b1cbd10f5a2f4a245c3a72201120624087a70f5a35ea240cd770f4635e21fdc37b07f510763988762870b1a7c6d140258b6a0f94712825d10be062c3b583ad083a219c3eb80248623120459280f316d50c0e1d7876b0e56184c18186890621071e1d69100837b0e14069c1c7037a034c0ea848b0636158c3d987a71555158e56c87ab154d122e0e380d303aa19fc56387a7159510be290875a84170acc6ef40d381a6158c0ea8acb03aa082c0e387ab1541082e0ea81c701a642e42b185f71595071e25e81bd03aa071c2d9842f0b72134c0098ac703b2025c0e7867b154228d4105861b15821a9c5648eb709160b9c2768f2c885f004c53041c7837a034c0ea81d9038210bc55041c1839e28d20dec1bd0382292a0dec1c703822a8406981c1188206f2306c2b30d721cf20ebcb8d0cfa30320e0c1d703821832310c7ab0f6635e2306cbc901a63104306461595e21e9c57a460d8396070457440d3a2f219fc069838583aa2ad2175c1c503aa2922069c0d303aa29d2069c62122f218340ea83850c36034c17580b31596186c0098615082222ac405802306ce29a230acad70f9a299a1c2c1d51596075431083850f4e2b1a1c2c5a103aa18840098615070a18ae2dc8a9e8c1b0754565862103aa18343d3907c8c1b1684009860d070a41f225dcac7159228d41d2827c870b12ec1c24621a45245e230ac1c5148118360e78a26837b06f451a46098cf643ea300c735214917f605b8bf48bef1e8c5644517812e145a279c6770cf62e3a24fc095012e2c0220cc3cf148509f63d0827c811b127c04643678f420d9a183c7af0831011602285f681c70c1c0714489875e471a1acc3590911008e14e802286831e9c1a043bf87860efa236c6cd09e5077e3a181de88cb119423644a58462129211fc765047d0a361cb828c832b16240ca437d9a7a0df2028c45d00a1106e1e083c507862ea220cc67724dd002620d8419001113d65148a7d09ea29ea2fdc3970c1117de618829b054e32022f8c6af1a3509ee36f8c828347367c397806a808b0aa414f82a5183d01060ff80450082068a080c27b02010e2627587a70a4507ce0f983892101177e26d85ef0bbe01ea2f7c03d007214022efc05b00be456209ed191015604f2293c0b71931148e5fb80b7193505662918526827b04f40ac447588ea175e01e87148a471fc429145d3815638322e1ca75016e292a00dc7e5003513962ae8525219e148a046c02703ca0232119c23309c907de330836503ed0e361c68d1e8b771ec43d58d7a8b6f1ec46bb45a39a361e9c68f459f8b3e2f222b1c5b118e10efe1e283bf17850d062628562824b0d04092459f816e31ea0a6c5270a46053430144c18982131469a45618e661d6a2acc0b71921152614f82a914f5151e154829f174914f626284bd1a1d14962ae8dd689f70cb403544e18d3a1a2c03544b1898a12f46a442f18eb60bc43b0441f878a0f3c38b43b38dfa135a1c3c4e10a4d0ba61cf8776828705340a141e581360792157c05f24ad0a266888d0b10f232c2131c2310556098a135c3831c4a127a016d05910f23452009c013005a05460e78099838a2ba2016c013005a026462083f8805b0264207802c8287050c0134099802600b404c815104d616e40ea81c5153e1e9c3d68a5723022952135c387051207540e28a570f4629520a8c013005a02648aa81c50cfe47340a7c14f181e1eb4608414f8f461e9c60640b9828603fc0c14099805a004c0ea81c501720264521904f038a075452485b90cfe37e452b8a5500ae2a7c15d90f88133045404c4101893e0e4205cc1c503aa004c525802d239a00b48aa82ed0cfe0714827801301722fa45cd8be717d62eb41d98be08173004c016867f22aa07145fa81c5173a2fcc02b8bf68133042c0808bd70136009c0a685fc805b07140ec8bc90027))) (q (q (ReplayFast.packedGroup 6 0xd0683381470a190be60b18308837b10340e781d9037a2cda148c049164509261988238842701241dd8282837b0f5c413852d11ea011a0b1c5d5008d043e0ec8b1e81a72d940118b0081830f2c5894049809245e406080d3114e2f5c838855b05aa10241f0919520bd034e06088a70232203c02481c505aa043c21380d302c614b45c387cd17f9058e0ec8bc6821f03044538bd702160ec41ae8213232a060c0b18d9f03c603042e088a7101e01240e285b90d4e134c81f81d917a62e0433c8bd08183012416a868f081206f4398810f018106f602482d50d1e10241f09093061214b42064151839e07645a14049809205441d3824905ce021c08c81d503790926024848682a339f4024c3a705aa01246558408809309240e282d502a2042c4538049011e082465f8291084e179c5f3829d17050a466208150849309240859071114e01242ad84110492229c0e2880f17d20b541048cbf1822303427983411882109a124c2490baa0d1a124c1c506aa16a488d872b043e205a10bc1cf1611078e15984910c1a09240f18291051e0e0410b82f48427042c1d8818905920f6c10982f88a2f15e42bd8b08892b145c24a8b8282c72f5c453866f236e058a2a5c7250aa514fe82f823722e10a46159829081830f846ed862701810f2629f854a816b450405a41058b320f24082438d8b760e321a2c3451595154e397826501ed140e7af8511204d084e0a98212879f12343b041ed83da453a1d0c0d3081207140ea9111023214b452643978bca17843a841bd8a5a2b020b0c57916cd053e1cb8aa70f5a2aa2069c0d3081207145f740d38a06109c20481bd02c2071400980d30cfe23fc0a787a7039e2bd20a7c1cf0741034e009847d01a615dc4078bd7029e023c33f85e7181a3044279855282c311f465f80d2829f0d544078161029d0e8656e8af515e20f3c1d045e78f9a2e3402b8b90837b07140de45b785362a8a0dec503084e10240de80130cfe16dc5c18beb039e2b9c6fc8cbf17d20f8c5f345b7914e165a2d4c1cf15e5165e0e78ae8863b165c5fb41bd8a06109c2049229037a09fc2dc801322f616a454f831d215a023c14e431d83aa290214ec22f053a0c740c045a983aa29522cbc6af17e516060ea8a568347367c3a385e909321acc0d1806b0cb61d6a2a5c5b71a3514fe3d687b31a39140e0ec8409097707145e44427881207145ce426b83160dcc1da82d320ce389487f826b0202066c1c8879f20d617940f48f928813109c25d81d90812104c65944f5839e2c7a25dc4270976102427a81cf164513d61eb853f09ea156c42b90ab236e05ec70b44f587ae44646d9817b009112fe04a8093184512ee20481d91965005e8c780171c2d127666e87a319b510b62018470884f10241e242599c16213a116c22d04b60962031c0631a8510360e78b5e87430a741d04409881207640e7840d08330f5c9084415a0e2229c5eb80a10ab610468ca908a881b2cdc1d8819f0bf2203c023852d0a6601e4682440983b2019c8bb43e38cf20d02173c2e703790f2e2088b6485cf166442b82e722d90f160ea8a8887431684357867b21a50e5e3d987b115ad099e01b8a92834b100c8c1408b84ba04fc42f81bb0b6a1dac0c58599035a0694045857304ce17942f685f30e7e07a428140a182162f5c4a980a10136156c0409207035d0d1e0e78b66865f229c2c08bd685cb3c6c16e82e11eee187c7f3428383161dac1f280f70c9a217c141825c85330b0c1cd882f0532204417242db8d761c1216bc5910bcd0a663b2882d105e208482c917c849b46ec2f0909c847f08bc33c8765049a0b5c11f8298849b1d948fb82db22960932075c37901d50c7e92c8d7485071f5c141430d9f26354439942bb90321e6a15ac3790c610a86167810323310a6614e920484ff165c89242738e424422048c397012101061dc859b23ca0102066c0cd045e0a6440a8801093a0942130c79b10322a8a11cc3c5068d079e35782a11fd503d61f182390ab62d3421386bd03cd02ee562827f156a03d42238261081a02ec8f7815704e6450c5648fad00ce0ad42d483cb074212e43b38639061909ce223840d0c722b2c2a6802f0b9d098655a80f5106a02cc05d844704c2450c5648ac70cee0d9c3d0866d14e90986223914323de0c6c86a8067147e2b6456d8acf0aea2a4404a86770d0506ae33b8ec281eb04ec33180bb956a09843b9813b0176098484781ab0756111c08c808f0c8603d413982bb0ba109ce13987671f5a440418784b9061b160c53a8a6115122a5c14d822f074619f41864261956a02ec130831f065e2b04206806709e90cbe05d813b063f0fa421684471f5a0c3c2978ac084e70f4420c426181ea2b2428f813b946a06e452540f58176192c56440bb956a2b1c05d826101ea04ec13986770f4242ec33485af055a12ea139c77304d904ee1308047017603d484783ab088e023c56486770f4244040ae854b04e503d632187730d0a199a05dcac704c2011c09d85a5063e111c1eb80671592160c33b87a10cd619a413e83a9055a28a488083fd081229b4537832f01ea02ea18fc261008e04ec2d2831f04da19dc3d08669055a12fc3208415037228a218fc261008e04ec2d283ab2202057456486770f4212fc20a827394ea292c54b82ad02661a9c7b4413b84c209cc22380671592) (ReplayFast.packedGroup 6 0x16f400581e721ae05f467082c31a3e1d9c6848c7b18620e6c14d836e83cf00941f391fe836b067c0d6852b06ee01e48ca83cb001d007600e81f082a3002c91481510f56101a09fc01b072e1d8208cc00b24520e3200ec01d06f900961a881b30ec1002e01281190016038c3478a2f0c9a03dc12e873f04ca1974393817f0ec5002e0e281d90b8a0464012800b0b7204fc16c859b0772339c8b681e701862f442cf9273187a0a8c76f413f839e07640128b368203062c1da8e2506e60b4c0804119804a002c1e44025801619fc08c813f036a009209fc119091e002c03ac0750f5a0d1a08cc3d90b660f6400585b9023211b488888f5027d033602d815a801748a400581d9019a0b6420340cd83b212ea05fcd370e320332005c00b070a0fe4005c5b905aa002c10b81e91bfe16d432680f707ca1f2c6d9825d10be1cd435681f7024e02cc14183bb011614ac0f68c7b1a2a34746188d090e3621d2005c4a90d76182c10582b30e7e02fc0058079099d085e0e2821683cf07140ec8b968397072c3d981e6839732e43d88cda829f072c0a74245893a1eb43d38cde84872ed43d68bb284832ca43d68b2a83eb07d43d987b118c907860f087b30f622dea10bcbc90f622fd2109c1d51d6a084a066c395213e1f8c04780ed0199084e0ea8a5283f307540a741f5986e1eb461c41ef869e1d820f6c7b107d60fcc64c8c5504c233d20f3ccbb0f5a32e2007c00f0a5507465d28ba7060e2e6a0c0c5f11a3d05f620f8c83078e33920b1c5f118f505363a3814d093105863d481e682ab1e8432341538d9a18fa012c5d50049048e348827a801b159c0064119824644e2082c119020905161d582e6828317941934125884e31aa081c2d50741028e2ad84e4801b157c0924001838a000400680a305da165a051c1c5014601e40008102827f07142d44123838a23fa088c1cf15c1040e29c830e81b72bb42968aea81a707145e540c187822e9a058c4a10a0100360e281d90019028e0008bec81030c745ce404382820a82006c0011791002e33082da8003002c051804300020d8c04040018016010c42f80b10806102412e800d0146209c6d880490b72134c25883630d2e400c0ff800108ae1a6a058c00b0496010e00583e50b6a028c021864f07d901d60e78b648087002c0518075021a0d5c2958043016101d603a80c0816302c428240c18426002a03ac0a3001600342dc869f09a612c41f282fb0e5207d417c837901ee193418c827304ca090c30c86970a0605f4282400d801601d405185b903161dac2da83e51c4a097409f800d09ba15b41b180c104961a5c0aa8db3096501d6051800b0b6a0f9403a852b01d636ca060c1e906ca1a5a058c24101ed020634b81e880eb020400580b1009201d41dd825d07ca1dac0c581f91b5d020600580b100ea16d463880490776002c1f285b50ed6028c2dc825d0316051409f81f9001a054c1c8856d046e048c040842b0a0a453c01b84b2816319340054075801609e4051400d8b2215cc23d82d68017002c006882702c50036051800b0612041c1f6400b80160034051852b021a067c1bb8595232a417c2b285010162003e08685952072140439684ac801b028c0d6800b87da32fc05185b9001600348de82ed0d4e134c007807503b230da03ac6a7001e01d425e903f03b219f4696407583b2343a007c4c5207e07640078c2f0cee30e2007c4c5207e19ec262903f03b219e4688400d839e2d9400583ed07ae23d40518b6906c612c403a8b2f028e419c86b85650ab602cc006800f15fe085c1b38af6801f0a9c00787c901b6127c5a8407596d20a443ac88a920b2003c57f924b042d003e82c818116cd00362f780748017028c0d681cf03de0d8c1eb88f50146002c02485b9001a003c597814720ce435c03a8567152612cc33a8b6902c22c041cd8b670ef2225c82a80c0801f102458e814700e9002e0e780a30522002c589800f07ae23d45b48759115222ac82c880b01a6417c2b28103109e1c640bd8cc08207040c28b82e91611040e0e88b6681a702cc069400f808a2cdc1ca824902a1002e05182910602142402485b907c2002c47a8363001a01d41ed861f001e2c0203ac5870206060a007c3db07c216e409f8457040e417c007856522be13542608001056201d416e9001048a3efa03acf2d048a3c62007c2b103d90036088842b00ea135401b86548017028c180804906821ca41dd800b001a161c0818365030500361f0818b027e020410386710a7d002e02480a30e520eec39683e10b22062c2dc800d001e002c21582d70ce215b40a986a3095e01e426a434181460c04284834107b70f6c2c3810309be33021edc3e1027e115c1038cc10797159482f4341822210ac28241bd872a0922051c1bd01460f2c2478340879706f405181bb0795022e075808a814706f425a80a30683076468a40a3837a0f6c051840d068214b404381bd2136424c1bb8d8f0aba055c413841f0812168481d87350f1a22a482c887903b234721a0c1bd0146128c84d83ca833b419c1a0855b021200dc0ce440d837a0b8c1e540eb8fa603ac09f843f010103ae1f08587223203fc169856501d50f6e0de80a303b20f6c413909b05c6344c61d8c8309461f3469743db879606f2051c1bd0b320f2c84d909305c6499c1bb916d00b2028a1e5c52d010d)) (q (ReplayFast.packedGroup 6 0x306004802380021f8200bc0171932002400b80c101b6038c2d281c3181a1abc3d487851156202c03680ad171e054401140e38012005c06d92131af5036e00081c31811005e00483e90772005c04e90892426326c0e18ba50a8e1ea421d8ce70bea49cc0408fea813b000464a40178772166c00483e900ae42240e180170f0e169414f8ce70cea49cc03a843b0bea030c18e84eb1dc101d63288161096e17d42e640178012015c0e183b921120fa414f8ce7242649cc21d85f50186148c0408ee08013002465f807500ae146c64c8017001201d402b851b209e0eac3c3907f0186031404e80db181a2e3c0a88bc11b6a0d2206dc09d0a4e22b467a409d8d5e35da004c017001202641388d1c8133413c02282bf010b1e1c06180c502c6167c7704009802e026468e878705aa166c1dc91bd213e1f8c004919f1b22021403ecce70d0234dc30b83b90ed2062408987210cae0094024400980021f8c076909f011e166c2d28767138a2f3c6868c7f1a42061c1e880b709b215f469b8ce703e2080438c867500fa30d41cd829b045e3e5412882c7058a1fec3ff87dd100a18cc42981a90b6e11dc27881310d62002204cc01700ae347484f87e301fe339c939843b222e17d4061859f00de026c02281631dc1012683586ea802f005c024833b1af61e4428d8056809300040248001002e0ee404c8d2b2112413c04e81f102462f5464180b7057e034e06180c503023b8204cc2710b92015a00bc017197e01d629d805780020222024cd29242634ba00bcd1f2426004e68c800183b20002005c35900da1772000c1cf000210a40058c410381002e0e080db000248a40ea801308120e7c08883d70206015c82790ad0b32005c2ff808f0aca012453a8771008e15e400584ef115241643bb87190a6613fc2118a5d07c62ac2024c04914fe2b6414e8a6a80af01d453a8ac702aa2ad2009c1d50c561dc475580e3209e0bac0aa8049038a295a000c17d0002034c04c400182fa002c06d87710002004c02390cb209e015c0c584090a5a05146a2800b0ee20004009804722aa002c08788a920b2492c6b1410f821e358c192815518e905160c5814720ce156c12c90aa80af05f40a2817d01b607140058001209e432c3b88013008e015c2968be080af07140058001219601240cf8bff173e015c8aa8bfa833f002c3b88001002614b4023417d81b62cdc005800121961dc4009819f008d036e06d8b6702fa0754564417d801600048658013010e14b46b240db83aa07040be8a350baa0714005800100264a0406d417d838205f43be8e7c83832cdc0ea8aa1001600048658013010e067e2968d148317002c2c2800082fb002c8e6800082bf0a9463341458016103c0004119828e194a088c8270289043e0248d66802f0f5c2cc83ab215a215c3ce801681a7002c209800080eb2b2c024c1110ed6002c087804900ea062c2da83e50812097442f87971b7e41dc103801302be0d742a581fc80eb043c03a81d90b7200ec005804900260c241d7811901a5043e0ec800b022201d4087817d033e00040ea8a82833f04442048585078905f6088807502f9043e0e7810e82fb07640e28baa822307640e7807502222cda0a8c5fd174d053e15282a9171904660cf83f88223076403a81110026002c0009176822301d408c811122ed046603a830900160fe400090cb01a714b4069411187ca16d416a876b001600042c2826a81eb0aa41528a6681830f0c060407583aa497403a848f001600040e040e38016000407181c51482294c14e87cd011e42b417540e3838a295203ac3d90b66002c0008d8680170444005862101c604442d1800b83b20714071800b00ea03d416c8df9175503d603a8111038a038c00581cb0ac610242a581f906ba1614197885e80eb038c03a8119029e03d4618414f81c6002c204868e823301d43b58111038a038c00581cb0ac607840fa84090a960f840a78dbf06ba07f41a1407582220714071800b0b7208f403a817d023209fc05781cf167e186c57282a7012e102407b885f050a134c745411981c6002c27a407580ea044608881d9023104460a88df902210466071840682230464088415182a204660f383710016071408c8bae83cf079c3d881c502322fd20f3c119038a038c5e4417d898a038c005853d04fe32e20a8c0e307190446071800b199e1eac65940e3a452038c08881c502a2019c109415181c605446fc81c5022248a42ea81cf0c290546914848102230824071d22901c605f40e2811100160eb440684088223002c5d987a7176d038e0be81c50016079c07181d5022217540a841e7838a002c2048bae82fb0714914800b048a090c24781cf048105460e78a2a8233002c34f8408801704643d387b302a2002c68f411982fa1eac08c800b02a2168a0bec119001635e20a8c1e702a205f408c800b0b721df40e28a9f0f4e16020f3c1d502fa073c08c800b14761e9c51f417d8232002c2dc8151075a05f42cd85d511ea446c1ea88d900f2101419084d7050e363c0f38efd038a02020f3c11900160e220bec151038a073c2ea8119001618520a8c1190016120208cc00b02a248a408c801d03aa0d1208cc151023209c4089828b094618340ec81510232044c32b909f011e1f8c0f8808519ce1a0433a8d370e4e0a2c13884a307721da491481890b8a) (ReplayFast.packedGroup 6 0x10629a800e805b003c909858f00821fdc21d85cf0aca01d48278673016200b403f80850f4a0282042c08f015901fe03f8085018102c62c7810d016214aa016cd1f1a3a338401687a11a35028605080be805b1d6401688a88183347c1df807f19ee0304154815e81830cc40e180c0817f070c5dd40ad8142070c5e040a18386053c0de40998b5e0e4a020c00f00ea0024881850900821fcc8448379034206c2047c7a903863032042c1c3022101fe0e18c1080eb14ec0074041869a126a007c00119920024623800100120104009800f0f4a070c6ba800101121a7c5f8400f8002023c0098041073e002402b807501d611046ca800f177a2e2c19882a500fe021411c8bf90e32302c0868cc10aca31c203ac0010132070c05080ad00ea33bc6ae8c4d054a06f203ac001073e160c03a8c2b18c6038c38d81b518b102b60008bbd17162f942fd8c0a81431a7c048409980020e7c2c2811d0386302c5de8be50b06038c865926c80eb000492d8074811f00240ce8016810b0e7c1fa81970aa20a6203ac2a50cfa025c14691d280c70d941b640498cbe133a020c0011ae60024024804100ae044c32b820e8093000400482470111003e0e18012801300240078aad18d2003c55680092426012403a84470b9e446c27c80c300c648a45d780b701a6332a03ac00f0b1e1fdc0078aad001201d403ec1c3175d01d65568cb280c7003c9098aad0012333a024c00f155a00240248ccd0b1e321c28d837f0a7501260078aad0012012428f8ccc8093003c909858f155a002403183b5086a0264826808f076a163c0c48769040a339c12b804880c7018c2d2800f155a002404792130b1e2ab43f1909f19ce19d412b807d008a0afc042807503862eca04cc3510b1e2ab4056814b00ba0cac3a683b7011f2ed40e18cba80c7003c9098aad00122edc0e18cbc801f0004004800f024a203c4539071194e323c2ad857500c62e8c8338415014236dc63b8c7f183a32a439b8d8d073219f42d287a504be1e32031c001038631fc65f8088801f003c65f8056801f018c00b800f06ba229c5eb80a120e2156c2ba8db7011e004c04c87191bea239a04cc399053e02fc3d2809901c7388c3bb408f8002203c6b9400f8012003a031c06301170eac88040638012005c833855b20e2003a00bc0011065003e0008cc88013002421e8001192a0004031808f053e003c04587a5002d022e000808b1ae902fe0008d5d1006318a031c0010116023c007800920ce167405f81ad01c6419c2ad835121ae051c1ee8062817f0004004800f011e022c05f90670b3a156c1a890d7028e0f746c781a506f214ac19480e38e6a03dc6e680e281ef00046b040e3800221e444b852f20aa473c03c8d3e817f419c2ad90d724ce125c02c81e481170004047800f00120b543b5808b1b62097442f85b507ca03dc09380b31b661ab4326852b0e6a04046b08001053e0f0438d80bf045e21642db82bb19dd02fe0008c508133000467787cd1855023e000808f0011018e08c832900c60de48c4916c811f12d468c400f801210f40008c95001210f40008009001e35cc004859b0772015c138828b1b1e435c000828b18a202fc6784017837a33c2007c0011ae6175400940098012005c071808f0132484c7d6843b0b9e1594265800f021e1e940818b9f0a5e2e62087cbff0a5e2f72081c00901c6026404785cf0996040c5ef87cd1709040e29a809981c602460008bf0811f038c00b83e900121dc416a8103021a024490987f32196106c088808f08660afc0878ba9174a2df40de8679172a02640e886a7006e0b94146410fa4260444865810f181e2e340de87cd177e02645f3410fa4260444865839f17ee06f46ce88a9115e1f1c2a18687021e02645bf4091800204341f4839f10ba2e8c603829f0f5e432c2958b8b057e023c1178679229a02441708dbd047d040e07180170012015c909811102062e72088c7af0f4a303a081c017053e002407180572426106c1f4839f0206150c29a82bf01860c740628df71dc213ac11f8b84821f043c0888be70f9a2e32088cd9d02aa22a43438b82821f2e443e68bea820720b4417905520b221e45ff8d9d17f5026608687f306a20262071c1c3002d030603f8bfe802f00243b882d50a12005c06080e307560bb4909907f2236173c1b186ff027d038e06080171f5a10ec2e785650996003c07140ed978a14bc5e540e38aaa3452060c0172452004a04cc043022e060a00bc017173a005c02b8099192e484c176800919361e846488879112e14bc82a830f0c021e0204ccc7b002f015c004801701320bb48a380c1171a2fec14d822f0e3621645f3863d0a5e2f62060d14724260eac004843b06c646142ce85f5077a0c745fb82cb0f4222a48058e2d05822e1204cc01700ae00241cf8bd124262f542d2809904fa2f1a00bc05700121d940c380b7079a005c1d582ed211e484c047911b08760a5c2fa907f01860adc0608cf305860cd43ef854518a503060698d670e3615fc0608c5681a71abc3d08f0a818308bc864401780ae00249098017057e011405b80d2802f346c82790cb0b4e0b5468f877102aa0b2c3d090910511002600b80c101c600247d6843b0b9e2f6c2b284cb001e14bc5fe400983860022071c0c1002e00241f482d52426427c3f18ce704ae01f206dc0011ae5)))) (q (q (q (ReplayFast.packedGroup 6 0xbc32d86570df6163443990b30e420dec27d401da452007401d40638ee21b347d680408093127c5a98093189100ee8b187710d9a147c0204025804a1a3434080630076163401286fb0cae039c6e881de8077071c01d81130cae0074004838f061100ee01d80250f060d44340868d07ba051c03f86ab0422039a012c0d3005e009434c8de306f20ddc1bd8f7d00d500960e38ce701c642cc2c680c100921c9c33080250f05038e06080d300921c9c1bc837700d70d3c03581b31c01012601786610e02339c43987e90f060d4402440c18182339c2c6855b038e05f2060c02f19ce42cc643837b065a159c0be802f21660dec06040db9c82144471b40d38e42077c2ae82ee81830cb42b385ca80c706cc0f7402f8ee21b3402085cf0dea339c3b886cd01b60104265919f099a00bc071858d0632034c393813706ea030430986f70df203dc031888f243e0d94000811f029e127c078856e81b7034c39386f519ce0c6437b86f901b61634265919f099a00bc09b80e301ee035403140f7a1aa1472071c15704e9018e031833881b71be494186f519ce0582069c6f50ee21b34439804081831c9c2a740b98e520c640ca880908f2173a031c45108b23f32030c25d00c2217a020c0630172036c020800101a609c406040d380021e440e680e28137026c0e680f68083018c06d804101a632fc01d40d3997e04e2020c0db0082018a050c0d3039a0282020c1030026073409c804082070eb415e908c811b040c0dc808c8173018c0b2818101b61e0c0b2801c812f127c04b80b8830348a4031417d8f06419c01d416f8f0606ec01d4169825a04bc5dd4105820a0c0c6764163a176047a0b0c013039a01020afc0090bf20c2204bc0970126028208cc23d0231055e11e849f01262d120aac62f240503be0b38f208033006478681711e2d03ae66580ef01d5053e0a78f2308ba3ca20a7c45908a23c920a5c35305e905163de85ca828712e42618d48827f127c11a40ad83a61e0c05680008273203c0164131812e19f46e08466825703e46a4412582f205bc7a641238aba3742090c50f0a223d8a082c30302562f8a07ccd4d0d5e322a079c1630302320a075cccb01e62dba068c4db09c6048205fc35b0ec102b67128104813b026c0dc80f880eb02fc0dc80ac806703ac0dc80a0800b0ac404e82b1000a147c0198b9c800b00141588c9880670ac40028c99056e0af403a83ad22020dd401986170d4a17cc0ed858d086243543a8840a80eb0ac40dc851b1625001615882b7000a305a029ce5702ee3a6a002c125000a1e8433c8771056e0af41588053005216bc41a91af07ae38946d9840310f601d42a68f99162a0a0c7c9824d042a441c2f183f703fe183c1f481231d363a047578e711d8222d416f87f5161a43c40e4833c80eb46bc58d8c6d0ee6048c03a8c9e80a7049400287a10562014c3428c9a80a70ac409280050f42014c64d86790412048c0938b9f15be01d45c94053a426326a002c1250cf21dc415b82bd05620a5c0028053018604c41d5908f2426163c88080c501a23c2478586a7094e3bfc36b82291e09034606283a30cf21dc429180d101021564639857f0ef2225c82a875921aa011a068c3a30cf244348258c8b094e0344820413180a62e74093c1b91625014e3b885af106a46bc1eb8db324ce100c029812712be1a9a093c6791d863cd40c98b12800b049415e82b1052e0e8c33c836121761dcc2d685cf096e001438c8775024e326a002c00501fa3212093c897113e41543e186ed0de2020432492190f01049615882bd192d048e04b8093162211ac58d411d9e623d840b4900482330c2c0498b5c822f2bfc33c8b5a822b13cc5c1867917d104460eb8be6821f2c1c3048b58821b00242e585ab010d041e15e8056817705dc0834001800202ea084c0011ab5041e0008862820700045bc410180021ed207fc0010a8103e60008bf881ef000469040eb80022f92071c0011549034e0008d0c8183000451c40bf80022e2a05cc001189902c60008c34815b000458240a180022d5a04dc00116d9023e0008ac4811b000460440898b1e41c401640858b1a0eda03fc1b3023101f6000800b228e2aec009407584760da2037c00106290196000862480c700046b8404180022d8a016c009010e198c0008d190012021c3318009010e00b4011c1bb004500b60058009010e008c1718041020e055c0328063005a036a032c00b0012021c032909b0045019600084a304e20222031c001063d01060008d92801f0004699400b8012021c33180010012021c0058373076a010404483130d26026c007404186ca00240438373076a02e4020809b092e066c0bd85248083050c013806f0a52110c385402d80020102005c009010e002c016843d00ae0c4c84983832136499c1da805903ca0ae41344041992a33246b0813919e100b61b980c30466003e1b28009010e02e40c2400b8012021c03280c30012021c1b98233028614a42928253076a413402f810901fe0232004c0010016003c5568bd7114e00b41ae800902160ec4044919503c500b61ae82cd01f1002e0078bd7022a026c005400f8012311c007802d0b1e01043fb807c808332cc016c009188e003c90980090a1200b4020807505660d943308063243e1f941e74075805a0104004835105660834330921f00c5) (ReplayFast.packedGroup 6 0x40c20acc1ef02b107e60fc80e7001e3ca20fccf2501e63c8a0fbc0f31fe107d6079901e83e302dc64541ef8f5e1e8468941ed81ce4092091c0f3001e403a04cc1ed09b605ec091403b813200ea09bc13700750436086803a827304e401d41ed913a00ea06cc0d90075048e091803a83d3218401d41e78bb600ea02bc05700750136026803a803f007c01d41e5a35600ea034c0690075058e0b1803a83c73d7401d41e1a28600ea042c08500750226044803a83bf10ec01d41dd8b7e00ea0ecc5150075075e3fb803a83ab17ac01d41d18bea00ea0e7c43d0075072e870803a805300a401d41c7906a00ea0e2c6f30075070e3b9803a83830dd401d41bda11e00ea0ddc7f9007506d686a803a836742ec01d41b1a22e00ea0d6d103007506a6422803a834b1d7c01d41a39f5a00ea0d0c54d0075067e2d5803a833b162401d419b8b5a00ea0cbc5af00750656265803a8327131c01d418b8b9e00ea0c4c5cb0075061e2e3803a830b163401d41838b1600ea0c0d03d007505f68d1803a82df072407a41618cc600ea0afcf2502d63d4a08dd2130075041e0818308807700ec08d403381160584083815f0066484c15e91af02ba0ac40df8361018a020409241618cc6041a0afc10d020d056e0df808082b334443d48d5e82af41fc2008219056905561a583a70e620b2419f876304420bda0a9c3df112a17420a8d0071fee03b47fe411b82c2046c8bf409789ee3e42046c097011902ae055924f02b5026603980988203398c0b88e9a818f031c08080f32025053e07a81b90041045e81a80e7204104467e880e71fb1043e7ea80e71f9d042e01a84208027004c4324101818e406a07ac10f160219ec08b40638ab6157403140c7801e039c814408f8002031c04782d10201031e04780c700520402063c08f0202031c53083a922020ab407a40c78a3e2b240198a35158e19e408580c70f4202b2085c033146a024c563851f159219e41d2889f1002476c53a82b10ba10406019813a81eb05741ef83d70b5e3622050c00109fa413c0508acb005a0ab406280f5218e1e8413640f58b86030c7858637218d02b60508aca814b054c2a48aa68143023c235800080230aac008402d8002413c8b14011869e1294056820d0022029412d865909c1005e088800f0215004e1bb91c280171334005922900f21e0a005c4cd2452004c00584cd099248a405080170059002e914800a80fb120c080864510e1002e266807d001645fa03ec4cd0f06133403e40e381c603d41538a5a829b0534775800f1de5053607380f31ddd052e71f800f1c89051e0988ead01ce3a8a098c0f3001e3a7a004c009010d046e005802d114e005a089c1130261046608d8118815308dc11880a8828b178438541438c6e2b1a086c58f021905060e481bf15cd04e686a855d0a4a42d406c41378b56173c2e584691bc104ce73085111d59044e0dc811282632ce40e18aea8247162492941219f16039c7c2411b838606e459b4119979207345744113839a2f2a088cfcd01ce3f4a085c0f31f950426227920081ff113c07f400f88ba003a081c537001d03de297800e81e7116400740f188aa003a076c453001d039e228800e81c3117c0074075824201d2069c30b01a502c61d3814a801b15c4006404f809e0552056c5f3028101fe28c81dc805700ac03f4091889a3fe2034c3090862011a020c52702a1008e0118c89088a02443a391ef21aa173c020852500d2180c872875b22863eb418640a388b6003a011c31b004502860e98000804719fc523802301410246051867f015a05bc4a985990026070c0e9800102be0242056c0a30cfe16c40b7810b148e0f940568012814716c43a385eb063602c4178866501c2171c091814d014503863a380b105e2068c332897d09a102c63a3829307020ddc1ad80bf044a0bd2050c67f002502761848c87008d026e3a08386812f14442878f46811b3d142898fd680eb3d64289902e80df074c079405781c219940bd8361009a046c20e8556809b46bc331808b02b901062d58144806700042e784cb158e198c321908f0002173c253837515921e848278a610cf246bc52580330602021c0ae81331ed100ce0458a96804304540884017802e0d540838400802f008400b807f0012011c5eb909b05c60692010c161008201fc1aa804d083200cc010829b045e023442c87190cbe015a026c3a714c601d2020c04d06ba02c403f80e70d9a003c04b80af089601bc02080a1013612e420b84cf1d410106837803300420274098804080df112c0588097015e01fc076800f0142026c03784b9082e19f475083b31d4903b6058807f001e00140338033013a04c404640e7801e025c05786a70212135c0a18eb681632c0403a81cd083202c2071c0f5154d034e08c8c4e804b12fc01240c19d9605ac76840b98c0e44b203fc77100821b3402b4065882e003a010c0050b260192007c00f0042340a031c1590ec10086914803b0b9e2cb4010403ba452015a007c00f061e16bc21d81cd168d00be00e8560804b127c590401d803a0d943b886cd004a01042c6919f0056468c86a85cf005e1f943b0848d00761bf4116403b80c61dc436680410172163486a851f19ce0dd401d406b893e342201dc309061e14bc01d80ed039a2baa01dc1c31a2900be3b886cd008216342e585670b9e)) (q (ReplayFast.packedGroup 6 0x1002013c003044a08a40398309020e009c0009163011a038c05283b5014e098a013c107015a1e1c0018659004e08a43a880a1212a038c093806f021d009e001821d045608a4039832b056a1d4c0f29231020e0284316801781c6044200ac09b02750046184810305f9000e0018297002a00441848047000e023c1d69231017207e40b5814901e6039c0af40118206000c051800b002e009c04780e300020294008802c804f000c0d680cf01aa009c0a68083028d005e08180030146002c00e8016804f033c82b814c802f023c07180b9014a010c0164015800600748f18059019e0532001c0a30016005c05e8309044e01b4001801d23c6118c025805d00b2087c0a6810301ee000423e8183002a01d4090802701ce184401a8e1302923ebc0858305106e41ec363902d1d2e013c101870d0c4640ac13780970d8a07448eb4027a02214447a94015803a002c56391e300b2005401c80f30192093c06386dd0295000e01380170006087c0904003804e07e401882dd0146005c05e80d1061203dc01b80e70a223d4c00582191f52142c18080b90012000c0f5823d008a00ec230811309be07a2001c0bd01a207e418480f705ba1fb485b90f10006073419e40378016404410f81210c22063c3f790e91166042a013c0d1002e07e400780f3004e087c7c0402781e6028c05e830901ee005c005912b05ba00c431a87ed060242dc07d80dd01be052402d80b908c205cc09880370076009c15f809f09a1034600b822702f201b205ec017000e089c0368179011d02a679380ed1e65024e096812f16fe024c571409983e22f7a026c83d23c500ce0c580330016352c6a487af1a1100ce6a58033001635243d08d4c8067001c0008033009a0502030c6a7015e045424a8e62809b008c0ea81a1000e00a40e3806102a500ce005803302360562019c1cf001604340008d4903be00cc0cc83ab009a022c0b083ff020a0f540e880bf01f2030c769408181a2036203cc47309a1010e0cb821a803b001c086801d03ae046200ec18b00f2007407840078316001c916835f075a0ff41ea80c32236019400481c102520e2c114807910720322003c07902fa060c0eb801d017a05d400388a500ca20e488d800902fe0644021814d013202fc0a19034808702f41af861d0ec5006e3a68760800f001c03280bd02fa20e40c1804702ea446c004801d0036075c0bf80c9029a00dc10c81810c76010c07b808080870f540548294803700f48ea81e7223602f40ba82b1223605fc27480651072002400e8081003603cc06280991e05006e06280991de9001e05e817d030601940ba911b06be075c0bf92550312122c0ca85650036010c0ab805b02f60b5c0f48007105506561c1837b230906061af876082ff0ac4061417d803a1342064c14d0192051a0bac01d02fa060c23f40998132022205fc52300821e84275408981122d9204dc1c9037e2ba2017c1a3107205d200fc1a30016067c0c0801f092605d404d85070e1642d42f080bf005d05d60d1800b0cc2028a09ac00b031500ae015811e81af0774023407b8d4e05bc029406b87a6208a031c38307f50096268800b8016073c0ba400b8016007406b86ff057a089c10f82b3057210b400e800b032a174c0ba8197000206240d781bb034a067402d846307020f74249807b05ea181c03190b5028e01b403583370049035e914801d032a000400581070cc205d40cb801d032a002c0d980d70ba6124c0a380d5002d035e0ba819703660774005809b02fe069c2178703026a02fc06b41a782ea065c005801d0352086c216417f82ea065c0058f970dc6180a0bad22902ea00740ca8425000105d600e8195037e000204dc5ed0bb2026a0acc1591a9104e676681771dcd03fe07f90a7021100760d1866106ca062c0ca8763003a00f48cd401d827220e4036801d07e2053e0a1814b83de40520a1c0e703e900768f3801d0286070c09c804701ee34520a1c13923ce050a0a4cf59001e3d4209cc19f03be068c09c814902fe479c08c4145896e062a0a1c009023101be03781430159049e114821d073a0a3a08bc1c903a62cda040c127008213ac29187a1018a062c004808101923b1403c84d11072128408b4127a5020512040c0810d5e049a0a2c55917d9048e26d80e481eb051407a8122828b051407a8fde828b03d482386db2089048e091904b0db23fa2091c6e90daa3f9207ac0f502461b3c3708fea824703d482486d31fc503d636886e50dba3f82044c08916d1038601081b701e901ce226912c808b011415f801680db01cc03640d3833e06742ef409983720202039c07301ce3fca039c43701da07da032c19f03fa019403c807302ea0fbc0a2809880cb019403c8149027102263578b1280cb02240918065023102260918065011101b60708ffa80cb0d9401181e100f201b40cf81df036632fc88d82b7000a06d43b0821903061d2c0ff84e70c0614843538065029e3ed478082772089019605786a700ca052c24a80d30d5e07b478381a71ecd07b60dc80f48297052c0f682770d9e3a02032c0af227a352424f8065029607b413b8e7883ff01e40cf81dd197e209c15b86a7029e031a0fec183031107b60078ea6824719840c58079036a03c60c184d081c3003c7f840a38146038409140a383da03c4051901083db07b480b41ef801e) (ReplayFast.packedGroup 5 0x3401281df006a00ac353802f01c20402017c02f092900ae00481df000e4a04015402f808e005401740358012004c006802503be005c0ee801a804300d418880eb02661b5401040359c9e05c472540219cca1444758401b808e1a9c00a8053004204b472581771cb9005624f80328027002401283d303be001c0e381e7038648b403383fd026a035c0b183a904ce01ec2988048801b002401c803703b2068c00380b5006a0754066846f08e620a4852801301fa063407482cf00360c8c0f48015043e02c401d8769030a0eb400687da8077002406281df000e02ac05a8025007600f411a812b1e6d00f6062849f02b63b1201dc0c5017e056c09c4039801200dc0ec81e300b6429433280fd217e11d201bc00700e5004e158820d002500d60048007089a077c048815522410056414833f243d004603181a100223cdc0bb900a8013002409a819f004a001c0cb819b006a056c6208014806b067c0048025032e00dc003815d026a00d41b08124806f002400381970116005201ac009032e067c012809b001207441ea819b212a15ac2b481cb0756022c8fa83ff20d60a02004c19f006a00240cb8118806b00d40cb8438806b065c17e402f825a003a00fc1a3003e124c017403182060272000c1fd0001004687180bf0271002e09180d88007000c234818a8007000c0058011003a00040c18189029e067c41c40038016062c008800f02ca00c4113800302ca00d402f8e0d02ce3c7c06a8e58806b059c0548f2a800700e41578003033e034c0ef804c80630594005818b0022003c00b8039055e05b40a840178062003a005c00f002e002c115803182da03ba005c5070316002c008801d045208ac20080010306062408881970142038a00bc01d006208ac114803903160abc238800b002206a420080a1002d00c600e822b045200e4238800f02da3f240678ee88023062c00e803d08e2002c0d481b1030612840c4819f002206f404d808e804b001c047400f801e3d9401285071eb5009600e800f1eca05147af8025032608a47a480e71eaa3e3c01e8e6708e2032c76a400f828a3d7c0128193001e03cc7aa8f5b00aa01942324025828a3d7c0188f65004a11bc2348f551eb618a401b8f3b006a00ec0288f6a807705147af802508de3d5401b8f3b006a00c47b284691eb6181401d8f0f09da02ec7a780ff0a1e1d547b6403b803a000401c80371e7600940a28f5f08d23d6c2378f5500623d9401a86290c0a44a44a0886d05aa42c4040810909d214c4043811e806f0074000822302f23d3a012c145004a3d7a018c1451ebe002c03c402d818205dc0b88ec8804f009c001822b0452))) (q (q (ReplayFast.packedGroup 4 0x4c24f8095056e02140448010801700240128761000a000c3b1801f03b2068c009800d03be001c2eb800b07ae48b403384011b6607ec15b807b002a04fc0b78f348017441c17f813d04aa031409c8089025602547208e351c8a204c71f4005800a04dc00f40058012007c0ec81df000a451405740058012007c009800300e200943b090bf002e00a43f281a3001a077c002925d08920adc6f880c3003207cc01080cb0059001600480030026005c0148025003e07640d1800d03be001492a801b03b60702002c009003e004c0018071004a1d8485f81d90ec6175c00b81a307d21e1c2fb806900661a9c005800500f9002e0af8133090a0472002c0090006004c00b81df0dba127c0294003801200943b08763003e0764009800d03be001c02b811f107a00fc01482f3062e380c00282b700ee155c07283330012015c014802b03b2068c0ef80070006011c85f802301b6002c0498033001d008e004802903be13ac05b816900c1002e24f80da800700240ec81a3028a008c00591d9000602fc00a8e42804b199400fc0250012071400f4025836200240fe40138012001c000400d801a1d3c3b08229043a01aa006c009004a004c00681d90306061c0e280071072009c1c58030801b00bc09a800c805f00240ef8829015d003641480090026) (ReplayFast.packedGroup 2 0x57409e818d0e960264007800300221da40c283ad06d5004627580bf00821a9c0d54003801200943b08005000e003400f800b0166071c0ae874b03460bfc06284eb03b238440018763056e021424481fb01e9003e004800d003e001400580b3038e07640ef8099004a1d84003815d0e96068c17f80c50006)) (q (ReplayFast.packedGroup 1 0x7400380090001001e0e78003022d0016086811880070d8400481b3243a00240128761000a003400f807f03b2068c0ef8007001602cc0e38e1105fe) (ReplayFast.packedGroup 0 0x30002001400184aa8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26090 : (runProg 6 (evenMask 217) (s26090,get4 s26090 0) p26090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h68 h72 h80 h84 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26090 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,Z7707,(R u1 Z3 1)⟩,⟨Z936,(R (R Z4644 u39 39) u103 103),Z936,Z936⟩,⟨(R (R Z1657 u80 80) u128 128),Z5299,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2523 49),Z6514,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3830,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1178,Z4979,Z1178,Z1178⟩,⟨Z1937,Z5538,Z1937,Z1937⟩,⟨Z2762,Z6966,Z2762,Z2762⟩⟩,⟨⟨Z488,Z4172,Z488,Z488⟩,⟨Z1360,(R (R Z5094 u39 39) u103 103),Z1360,Z1360⟩,⟨(R Z2184 u108 108),Z5708,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2887 u128 128),Z7158,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u68 Z605 68),Z4406,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1489 93),Z5211,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z5859,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3207 u128 128),Z7522,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R Z7765 u128 128),(R u65 Z30 65)⟩,⟨(R u84 Z1028 84),Z4718,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1737,Z5430,Z1737,Z1737⟩,⟨(R u113 Z2558 113),(R Z6628 u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,⟨Z1210,(R (R Z5004 u39 39) u103 103),Z1210,Z1210⟩,⟨Z1963,Z5572,Z1963,Z1963⟩,⟨Z2781,Z6993,Z2781,Z2781⟩⟩,⟨⟨Z509,Z4219,Z509,Z509⟩,⟨Z1405,Z5118,Z1405,Z1405⟩,⟨Z2235,Z5733,Z2235,Z2235⟩,⟨(R u124 Z2973 124),(R Z7247 u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4478,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),Z5229,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),Z6090,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3266,Z7576,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R Z7814 u128 128),(R u65 Z67 65)⟩,⟨Z1102,Z4922,Z1102,Z1102⟩,⟨Z1800,Z5467,Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z6892,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4062,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1254,(R (R Z5029 u39 39) u103 103),Z1254,Z1254⟩,⟨(R u8 Z2048 8),Z5612,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2834 u103 103),Z7028,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z541,Z4316,Z541,Z541⟩,⟨(R u84 Z1441 84),Z5146,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R u44 Z2263 44) u60 60),Z5784,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3028 124),(R Z7331 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4531,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1555 29),Z5256,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6198,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3328,Z7637,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3738,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,(R (R Z4958 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1845,Z5501,Z1845,Z1845⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6926,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4122,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,Z5060,Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2853,Z7114,Z2853,Z2853⟩⟩,⟨⟨Z563,Z4354,Z563,Z563⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5166 u39 39) u103 103),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2316 109),(R (R Z5818 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7383,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4591 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5278,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6430,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3464,Z7674,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3539,(R Z7726 u128 128),(R u1 Z18 1)⟩,⟨(R Z960 u20 20),Z4658,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5305,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6548,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,(R (R Z4983 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1946,Z5547,Z1946,Z1946⟩,⟨Z2769,Z6973,Z2769,Z2769⟩⟩,⟨⟨Z496,Z4187,Z496,Z496⟩,⟨Z1370,Z5100,Z1370,Z1370⟩,⟨Z2189,(R (R Z5717 u39 39) u103 103),Z2189,Z2189⟩,⟨Z2893,(R Z7166 u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4422,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),Z5216,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6030,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3216,Z7531,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7782,Z35⟩,⟨(R u84 (R u68 Z1034 68) 84),Z4907,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1753,Z5444,Z1753,Z1753⟩,⟨(R u49 Z2578 49),Z6678,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3882,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u8 Z1221 8),Z5010,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1967,Z5580,Z1967,Z1967⟩,⟨Z2785,(R Z7000 u128 128),Z2785,Z2785⟩⟩,⟨⟨Z513,Z4227,Z513,Z513⟩,⟨Z1409,Z5123,Z1409,Z1409⟩,⟨(R Z2239 u108 108),Z5745,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z2984 124),Z7259,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z750,Z4510,Z750,Z750⟩,⟨(R u93 Z1528 93),Z5234,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),Z6102,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3273,Z7591,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R Z7839 u128 128),(R u65 Z71 65)⟩,⟨Z1114,Z4928,Z1114,Z1114⟩,⟨(R Z1814 u103 103),Z5474,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,(R Z6900 u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4080,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u93 Z1281 93),(R (R Z5034 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2068,(R (R Z5627 u39 39) u103 103),Z2068,Z2068⟩,⟨(R Z2838 u103 103),Z7037,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z545,Z4327,Z545,Z545⟩,⟨Z1445,Z5151,Z1445,Z1445⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z5792 u39 39) u103 103),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z3032 124),(R Z7342 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4536,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1565 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6274,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3393,(R Z7642 u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1145,Z4964,Z1145,Z1145⟩,⟨(R u68 Z1851 68),(R (R Z5513 u39 39) u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2708 113),Z6946,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1336,(R (R Z5065 u39 39) u103 103),Z1336,Z1336⟩,⟨Z2136,Z5668,Z2136,Z2136⟩,⟨Z2858,(R Z7127 u128 128),Z2858,Z2858⟩⟩,⟨⟨Z568,Z4366,Z568,Z568⟩,⟨(R u29 Z1470 29),(R (R Z5171 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7391 u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z883,Z4619,Z883,Z883⟩,⟨Z1606,Z5283,Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6450,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3489,(R Z7681 u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z7735,(R u65 Z22 65)⟩,⟨(R u84 Z971 84),Z4671,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5312,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6566 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z255,Z3861,Z255,Z255⟩,⟨Z1198,Z4990,Z1198,Z1198⟩,⟨Z1950,(R (R Z5559 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2773,Z6980,Z2773,Z2773⟩⟩,⟨⟨Z500,Z4198,Z500,Z500⟩,⟨Z1377,Z5106,Z1377,Z1377⟩,⟨(R u44 Z2198 44),Z5723,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2928 113),Z7203,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z671,(R (R Z4439 u39 39) u103 103),Z671,Z671⟩,⟨(R u93 Z1499 93),Z5221,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),Z6054,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3237,Z7541,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R Z7786 u128 128),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z4911,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,(R (R Z5456 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R Z6705 u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3889,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u84 Z1232 84),Z5017,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1972,Z5599,Z1972,Z1972⟩,⟨Z2805,Z7005,Z2805,Z2805⟩⟩,⟨⟨Z530,Z4238,Z530,Z530⟩,⟨Z1414,Z5133,Z1414,Z1414⟩,⟨(R u44 Z2246 44),Z5757,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z2988 124),Z7278,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4519,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1532 93),Z5242,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),Z6130,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3280,(R Z7604 u128 128),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3707,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1119,Z4932,Z1119,Z1119⟩,⟨(R u44 Z1820 44),(R (R Z5483 u39 39) u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6908,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z4091 u39 39) u103 103),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u93 Z1293 93),Z5042,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5632,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2842,Z7057,Z2842,Z2842⟩⟩,⟨⟨Z551,Z4336,Z551,Z551⟩,⟨(R u124 Z1449 124),(R (R Z5157 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2301 45),Z5797,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3051,Z7353,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z793 16),Z4546,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1569 29),Z5264,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6369,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3427,(R Z7651 u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3797,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1154,Z4968,Z1154,Z1154⟩,⟨(R u68 Z1860 68),Z5522,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2720 113),Z6954,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z472,Z4147,Z472,Z472⟩,⟨Z1349,Z5069,Z1349,Z1349⟩,⟨Z2161,(R (R Z5682 u39 39) u103 103),Z2161,Z2161⟩,⟨Z2866,(R Z7136 u128 128),Z2866,Z2866⟩⟩,⟨⟨(R u44 Z575 44),Z4374,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1474 29),Z5178,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),(R (R Z5828 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,(R Z7500 u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4630 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u16 Z1625 16),(R (R Z5287 u39 39) u103 103),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2514 113),Z6462,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3496,Z7688,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R Z7747 u128 128),(R u65 Z26 65)⟩,⟨(R u84 (R u68 Z1021 68) 84),Z4696,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨Z1729,Z5424,Z1729,Z1729⟩,⟨(R u113 Z2554 113),(R Z6598 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨Z1203,Z4995,Z1203,Z1203⟩,⟨Z1957,(R (R Z5564 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2777,Z6986,Z2777,Z2777⟩⟩,⟨⟨Z504,Z4212,Z504,Z504⟩,⟨Z1390,Z5110,Z1390,Z1390⟩,⟨Z2231,(R (R Z5727 u39 39) u103 103),Z2231,Z2231⟩,⟨Z2946,Z7230,Z2946,Z2946⟩⟩,⟨⟨Z696,Z4462,Z696,Z696⟩,⟨(R u29 Z1504 29),Z5225,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),Z6078,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3259 u128 128),(R Z7545 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3633,Z7803,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u93 Z1083 93),Z4916,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1788 u39 39),Z5462,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),Z6887,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z4052,Z340,Z340⟩,⟨(R u84 Z1240 84),Z5023,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u8 Z2043 8),Z5604,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2820,Z7012,Z2820,Z2820⟩⟩,⟨⟨Z535,Z4250,Z535,Z535⟩,⟨(R (R Z1437 u20 20) u60 60),Z5141,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2253 44),(R (R Z5767 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3022 u60 60),Z7312,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z4524 u39 39) u103 103),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1536 93),Z5249,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,Z6156,Z2435,Z2435⟩,⟨Z3317,(R Z7631 u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1132,Z4954,Z1132,Z1132⟩,⟨(R u44 Z1826 44),Z5489,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6916 u128 128),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u8 Z369 8),Z4096,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1310,Z5053,Z1310,Z1310⟩,⟨(R u45 Z2084 45),Z5646,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2847,(R Z7094 u128 128),Z2847,Z2847⟩⟩,⟨⟨Z559,Z4347,Z559,Z559⟩,⟨(R u84 Z1453 84),Z5161,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2312 45),Z5807,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3093 124),Z7364,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4559 u39 39) u103 103),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1583 93),Z5273,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2494 49),Z6382,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3456,(R Z7659 u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3823,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1169,Z4974,Z1169,Z1169⟩,⟨(R u109 Z1905 109),Z5531,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,Z6961,Z2749,Z2749⟩⟩,⟨⟨Z482,(R (R Z4158 u39 39) u103 103),Z482,Z482⟩,⟨Z1356,Z5089,Z1356,Z1356⟩,⟨Z2179,Z5688,Z2179,Z2179⟩,⟨Z2876,Z7146,Z2876,Z2876⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4391 u39 39) u103 103),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1485 93),Z5185,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),(R (R Z5834 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3182,Z7509,Z3182,Z3182⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4635 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1653 u80 80),Z5293,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2518 113),Z6478,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,Z7697,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,(R Z7711 u128 128),(R u1 Z5 1)⟩,⟨(R Z957 u20 20),(R (R Z4647 u39 39) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5301,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2524 49),Z6534,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,Z4980,Z1181,Z1181⟩,⟨Z1940,Z5541,Z1940,Z1940⟩,⟨Z2763,(R Z6970 u128 128),Z2763,Z2763⟩⟩,⟨⟨Z489,Z4174,Z489,Z489⟩,⟨Z1362,Z5096,Z1362,Z1362⟩,⟨(R Z2185 u108 108),(R (R Z5709 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2888 u128 128),Z7159,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4414,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5213,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z5864,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3208 u128 128),Z7523,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R Z7767 u128 128),(R u65 Z31 65)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z4730,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1749,Z5434,Z1749,Z1749⟩,⟨Z2575,Z6654,Z2575,Z2575⟩⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,⟨(R u8 Z1211 8),Z5006,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1964,Z5573,Z1964,Z1964⟩,⟨Z2782,Z6995,Z2782,Z2782⟩⟩,⟨⟨Z510,Z4220,Z510,Z510⟩,⟨Z1406,(R (R Z5119 u39 39) u103 103),Z1406,Z1406⟩,⟨(R Z2236 u108 108),Z5738,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z2975 124),Z7248,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z722,(R (R Z4483 u39 39) u103 103),Z722,Z722⟩,⟨(R u29 Z1509 29),Z5230,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z6094,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3267,(R Z7577 u128 128),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R Z7816 u128 128),(R u65 Z68 65)⟩,⟨Z1107,Z4923,Z1107,Z1107⟩,⟨Z1811,Z5468,Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z6893,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4075,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z5030 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2049 8),Z5613,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2835,(R Z7030 u128 128),Z2835,Z2835⟩⟩,⟨⟨Z542,Z4318,Z542,Z542⟩,⟨Z1442,Z5147,Z1442,Z1442⟩,⟨(R (R u44 Z2265 44) u60 60),Z5785,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 Z3029 124),Z7332,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4532,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1556 29),Z5257,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6214,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3335,Z7638,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1142,Z4959,Z1142,Z1142⟩,⟨Z1847,Z5502,Z1847,Z1847⟩,⟨(R u84 Z2673 84),Z6927,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5061,Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z5658,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2854,Z7120,Z2854,Z2854⟩⟩,⟨⟨Z564,Z4356,Z564,Z564⟩,⟨(R u124 Z1458 124),(R (R Z5167 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2317 109),(R (R Z5819 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7386,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4595,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z5279,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6434,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,(R Z7677 u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R Z7729 u128 128),(R u65 Z19 65)⟩,⟨Z962,Z4659,Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5306,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6550,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3855,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1195,Z4984,Z1195,Z1195⟩,⟨Z1947,(R (R Z5551 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2770,Z6974,Z2770,Z2770⟩⟩,⟨⟨Z497,Z4188,Z497,Z497⟩,⟨Z1374,Z5101,Z1374,Z1374⟩,⟨(R u44 Z2193 44),Z5718,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u49 Z2895 49),(R Z7169 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4427,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),Z5217,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6034,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3233,Z7533,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,Z7783,(R u1 Z40 1)⟩,⟨(R u84 (R u68 Z1035 68) 84),Z4908,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1756,Z5449,Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z6688 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3884,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u84 Z1228 84),Z5011,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1968,Z5588,Z1968,Z1968⟩,⟨Z2786,Z7001,Z2786,Z2786⟩⟩,⟨⟨Z518,Z4231,Z518,Z518⟩,⟨Z1410,Z5125,Z1410,Z1410⟩,⟨(R Z2240 u108 108),Z5746,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z2985 124),(R Z7264 u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z768,Z4514,Z768,Z768⟩,⟨(R u93 Z1529 93),Z5236,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6114,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3274,(R Z7596 u128 128),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3672,(R Z7845 u128 128),Z88⟩,⟨Z1116,(R (R Z4929 u39 39) u103 103),Z1116,Z1116⟩,⟨Z1815,Z5475,Z1815,Z1815⟩,⟨(R Z2649 u60 60),Z6901,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u8 Z356 8),Z4082,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1286 93),(R (R Z5035 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2070,(R (R Z5628 u39 39) u103 103),Z2070,Z2070⟩,⟨(R Z2839 u103 103),Z7042,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z546,Z4328,Z546,Z546⟩,⟨(R u124 Z1446 124),Z5152,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2297 45),(R (R Z5794 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3033 124),Z7345,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4538,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1566 29),Z5261,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6292 u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3413,Z7643,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1146,Z4965,Z1146,Z1146⟩,⟨(R u68 Z1854 68),Z5516,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2713 113),Z6950,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,⟨Z1341,Z5066,Z1341,Z1341⟩,⟨(R u44 Z2150 44),Z5670,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2862,Z7128,Z2862,Z2862⟩⟩,⟨⟨(R u44 Z569 44),Z4367,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1471 29),Z5172,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7396 u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4622 u39 39) u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u16 Z1616 16),Z5284,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2511 113),Z6451,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3491,(R Z7684 u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7736,(R u65 Z23 65)⟩,⟨Z980,Z4679,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5421,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6578,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3866,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1199,Z4991,Z1199,Z1199⟩,⟨Z1951,(R (R Z5560 u39 39) u103 103),Z1951,Z1951⟩,⟨Z2774,(R Z6981 u128 128),Z2774,Z2774⟩⟩,⟨⟨Z501,Z4203,Z501,Z501⟩,⟨Z1380,(R (R Z5107 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u44 Z2199 44),Z5724,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u113 Z2933 113),Z7207,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4444,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1500,Z5222,Z1500,Z1500⟩,⟨(R u109 Z2361 109),Z6062,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3254,Z7542,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7790 u128 128),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z4912,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,Z5458,Z1762,Z1762⟩,⟨(R u49 Z2590 49),(R Z6708 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3890,Z300,Z300⟩,⟨(R u84 Z1234 84),Z5019,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1974,(R (R Z5600 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2815,(R Z7008 u128 128),Z2815,Z2815⟩⟩,⟨⟨Z531,Z4240,Z531,Z531⟩,⟨Z1416,Z5138,Z1416,Z1416⟩,⟨(R u44 Z2247 44),(R (R Z5763 u39 39) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2997,(R Z7282 u128 128),Z2997,Z2997⟩⟩,⟨⟨(R Z774 u80 80),Z4520,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1533 93),Z5243,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),Z6150,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3284,(R Z7611 u128 128),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1121,Z4933,Z1121,Z1121⟩,⟨Z1821,(R (R Z5484 u39 39) u103 103),Z1821,Z1821⟩,⟨(R (R Z2653 u20 20) u60 60),Z6909,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4092 u39 39) u103 103),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1304,Z5047,Z1304,Z1304⟩,⟨(R (R Z2080 u72 72) u103 103),Z5638,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2844,Z7064,Z2844,Z2844⟩⟩,⟨⟨Z555,(R (R Z4338 u39 39) u103 103),Z555,Z555⟩,⟨(R u84 Z1450 84),Z5158,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2303 45),Z5802,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3080 124),Z7356,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4550,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1580 93),Z5266,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z6370,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3451,Z7654,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3799,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1155,Z4970,Z1155,Z1155⟩,⟨(R u68 Z1863 68),(R (R Z5524 u39 39) u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2731,(R Z6958 u128 128),Z2731,Z2731⟩⟩,⟨⟨Z475,Z4148,Z475,Z475⟩,⟨Z1353,Z5071,Z1353,Z1353⟩,⟨Z2170,(R (R Z5683 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2867,Z7139,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z577 16),Z4378,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1477 29),Z5179,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3169,Z7501,Z3169,Z3169⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4631 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u16 Z1626 16),(R (R Z5288 u39 39) u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2515 113),Z6470,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3498,Z7691,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,Z7754,(R u65 Z27 65)⟩,⟨(R u84 (R u68 Z1023 68) 84),Z4702,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1730,Z5425,Z1730,Z1730⟩,⟨(R u113 Z2555 113),(R Z6600 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨(R u8 Z1204 8),Z4997,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1960,(R (R Z5565 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2778,Z6987,Z2778,Z2778⟩⟩,⟨⟨Z506,Z4214,Z506,Z506⟩,⟨Z1394,Z5114,Z1394,Z1394⟩,⟨Z2232,(R (R Z5728 u39 39) u103 103),Z2232,Z2232⟩,⟨Z2965,Z7233,Z2965,Z2965⟩⟩,⟨⟨(R Z718 u80 80),Z4466,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),Z5226,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),Z6081,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3260 u128 128),(R Z7560 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3637,Z7805,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1091,Z4917,Z1091,Z1091⟩,⟨Z1789,Z5463,Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z6888,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z343,Z4054,Z343,Z343⟩,⟨Z1242,Z5024,Z1242,Z1242⟩,⟨Z2044,Z5606,Z2044,Z2044⟩,⟨Z2822,Z7014,Z2822,Z2822⟩⟩,⟨⟨Z536,Z4251,Z536,Z536⟩,⟨(R (R Z1438 u20 20) u60 60),Z5142,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2255 44),Z5770,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3023 u60 60),(R Z7319 u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z780 16),Z4526,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1552,(R (R Z5250 u39 39) u103 103),Z1552,Z1552⟩,⟨(R u44 (R u16 Z2442 16) 44),(R Z6168 u128 128),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3318,Z7633,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3732,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1133,Z4955,Z1133,Z1133⟩,⟨(R u44 Z1829 44),Z5494,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u124 Z2665 124),Z6920,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z4099,(R u8 (R Z376 u4 4) 8),(R u8 (R Z376 u4 4) 8)⟩,⟨Z1311,Z5056,Z1311,Z1311⟩,⟨(R u109 Z2110 109),Z5648,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2849,Z7102,Z2849,Z2849⟩⟩,⟨⟨Z560,Z4348,Z560,Z560⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5163,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2313 109),Z5809,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z7369 u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 Z800 16),(R (R Z4560 u39 39) u103 103),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u93 Z1590 93),Z5275,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z6386,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3458,Z7662,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3826,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1170,Z4975,Z1170,Z1170⟩,⟨(R u109 Z1906 109),(R (R Z5534 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,Z6962,Z2750,Z2750⟩⟩,⟨⟨Z483,(R (R Z4159 u39 39) u103 103),Z483,Z483⟩,⟨Z1357,Z5091,Z1357,Z1357⟩,⟨Z2180,Z5698,Z2180,Z2180⟩,⟨Z2878,Z7147,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4392 u39 39) u103 103),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1486 93),Z5188,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),(R (R Z5837 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,(R Z7511 u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4636 u39 39) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1654 u128 128),Z5294,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2519 113),Z6486,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3527,Z7699,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3536,Z7718,(R u1 Z9 1)⟩,⟨(R Z958 u20 20),Z4651,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5302,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z6538,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1184,Z4981,Z1184,Z1184⟩,⟨Z1943,(R (R Z5543 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2764,Z6971,Z2764,Z2764⟩⟩,⟨⟨Z491,Z4176,Z491,Z491⟩,⟨Z1368,Z5097,Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z5710,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2891 u128 128),(R Z7162 u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4416,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z5865,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3209,Z7525,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,Z7770,(R u65 Z32 65)⟩,⟨(R u84 (R u68 Z1031 68) 84),Z4904,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1750,Z5438,Z1750,Z1750⟩,⟨(R u49 Z2576 49),Z6674,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z292,Z3880,Z292,Z292⟩,⟨(R u8 Z1215 8),Z5007,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1965,Z5577,Z1965,Z1965⟩,⟨Z2783,Z6996,Z2783,Z2783⟩⟩,⟨⟨Z511,(R (R Z4222 u39 39) u103 103),Z511,Z511⟩,⟨Z1407,Z5121,Z1407,Z1407⟩,⟨(R Z2237 u108 108),Z5739,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z2976 124),Z7251,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z724,Z4498,Z724,Z724⟩,⟨(R u29 Z1510 29),Z5231,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2394 45),(R Z6098 u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3268,(R Z7587 u128 128),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,Z7833,(R u65 Z69 65)⟩,⟨Z1108,Z4924,Z1108,Z1108⟩,⟨(R Z1812 u103 103),Z5469,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),Z6895,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4078,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1260 29),(R (R Z5031 u39 39) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u8 Z2050 8),Z5618,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2836 u103 103),(R Z7033 u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z543,Z4319,Z543,Z543⟩,⟨(R u124 Z1443 124),Z5148,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z5789 u39 39) u103 103),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z3030 124),Z7334,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4533,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1557 29),Z5258,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2455 16),Z6218,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3337,Z7640,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1143,Z4961,Z1143,Z1143⟩,⟨(R u68 Z1848 68),Z5504,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6928,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z5062,Z1329,Z1329⟩,⟨(R u109 Z2128 109),Z5662,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2855,Z7123,Z2855,Z2855⟩⟩,⟨⟨Z565,Z4362,Z565,Z565⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5168 u39 39) u103 103),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2318 109),(R (R Z5821 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7387 u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4604,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z5280,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),(R Z6448 u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3471,Z7678,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,(R Z7731 u128 128),(R u65 Z20 65)⟩,⟨(R u84 Z967 84),Z4666,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5308,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6554,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3856,Z244,Z244⟩,⟨Z1196,Z4986,Z1196,Z1196⟩,⟨Z1948,Z5553,Z1948,Z1948⟩,⟨Z2771,Z6976,Z2771,Z2771⟩⟩,⟨⟨Z498,Z4194,Z498,Z498⟩,⟨Z1375,Z5102,Z1375,Z1375⟩,⟨(R u44 Z2196 44),Z5720,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u113 Z2921 113),Z7176,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4434,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5218,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6046,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3234,(R Z7538 u128 128),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,Z7784,(R u1 Z41 1)⟩,⟨(R u84 Z1037 84),Z4909,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1759,Z5454,Z1759,Z1759⟩,⟨(R u49 Z2587 49),(R Z6697 u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3885,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1229,(R (R Z5013 u39 39) u103 103),Z1229,Z1229⟩,⟨Z1969,Z5593,Z1969,Z1969⟩,⟨Z2787,Z7003,Z2787,Z2787⟩⟩,⟨⟨Z519,Z4234,Z519,Z519⟩,⟨Z1411,Z5128,Z1411,Z1411⟩,⟨(R u44 Z2243 44),Z5748,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z2986 124),Z7267,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4515,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1530 93),Z5238,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),Z6118,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3278,Z7597,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1117,Z4930,Z1117,Z1117⟩,⟨(R Z1817 u103 103),Z5476,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6905,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z357 8),Z4087,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1287 93),Z5038,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2073,(R (R Z5630 u39 39) u103 103),Z2073,Z2073⟩,⟨Z2840,Z7049,Z2840,Z2840⟩⟩,⟨⟨Z547,Z4330,Z547,Z547⟩,⟨(R u84 Z1447 84),Z5153,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2299 45),(R (R Z5795 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3034 124),Z7349,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4539,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1567 29),Z5262,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6354,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3417,Z7646,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3794,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1147,Z4966,Z1147,Z1147⟩,⟨Z1856,Z5520,Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z6951,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,⟨Z1343,Z5067,Z1343,Z1343⟩,⟨(R u44 Z2151 44),Z5674,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2864,Z7129,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z571 16),Z4368,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1472 29),Z5173,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7397 u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4623 u39 39) u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u16 Z1623 16),(R (R Z5285 u39 39) u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2512 113),Z6454,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,(R Z7686 u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3568,(R Z7740 u128 128),(R u65 Z24 65)⟩,⟨Z988,Z4691,Z988,Z988⟩,⟨Z1712,Z5422,Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6580,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3868,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1200,Z4993,Z1200,Z1200⟩,⟨Z1954,(R (R Z5561 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2775,Z6983,Z2775,Z2775⟩⟩,⟨⟨Z502,Z4210,Z502,Z502⟩,⟨Z1383,Z5108,Z1383,Z1383⟩,⟨Z2209,(R (R Z5725 u39 39) u103 103),Z2209,Z2209⟩,⟨(R u113 Z2934 113),(R Z7214 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z683 16),Z4447,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u29 Z1501 29),Z5223,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6066,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3255,Z7543,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7793 u128 128),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),(R (R Z4913 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,Z5459,Z1763,Z1763⟩,⟨(R u49 Z2591 49),Z6884,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z306 8),Z3935,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1236,(R (R Z5021 u39 39) u103 103),Z1236,Z1236⟩,⟨Z1975,Z5601,Z1975,Z1975⟩,⟨Z2817,Z7010,Z2817,Z2817⟩⟩,⟨⟨Z533,Z4246,Z533,Z533⟩,⟨Z1419,Z5139,Z1419,Z1419⟩,⟨(R u44 Z2249 44),(R (R Z5764 u39 39) u103 103),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z2999,(R Z7286 u128 128),Z2999,Z2999⟩⟩,⟨⟨Z776,(R (R Z4522 u39 39) u103 103),Z776,Z776⟩,⟨(R u93 Z1534 93),Z5245,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2424 109),Z6153,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3289 u60 60),Z7618,(R Z3289 u60 60),(R Z3289 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3725,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1124,Z4935,Z1124,Z1124⟩,⟨(R u44 Z1823 44),(R (R Z5486 u39 39) u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6911,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4094,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1307,Z5049,Z1307,Z1307⟩,⟨(R (R Z2081 u72 72) u103 103),Z5643,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2845,(R Z7067 u128 128),Z2845,Z2845⟩⟩,⟨⟨Z556,(R (R Z4340 u39 39) u103 103),Z556,Z556⟩,⟨Z1451,Z5159,Z1451,Z1451⟩,⟨(R u45 Z2305 45),Z5803,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3082 124),(R Z7361 u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4551,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1581 93),Z5267,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z6371,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3452,Z7656,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3800,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1158,(R (R Z4971 u39 39) u103 103),Z1158,Z1158⟩,⟨(R Z1865 u108 108),Z5525,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,Z6959,Z2734,Z2734⟩⟩,⟨⟨Z478,Z4150,Z478,Z478⟩,⟨Z1354,Z5072,Z1354,Z1354⟩,⟨Z2171,(R (R Z5685 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2869,Z7141,Z2869,Z2869⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4388,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u29 Z1483 29),Z5182,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,(R (R Z5831 u39 39) u103 103),Z2329,Z2329⟩,⟨Z3180,Z7504,Z3180,Z3180⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4632 u39 39) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1628,(R (R Z5290 u39 39) u103 103),Z1628,Z1628⟩,⟨(R u113 Z2516 113),Z6474,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3503,Z7693,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3582,Z7757,(R u65 Z28 65)⟩,⟨(R u84 (R u68 Z1025 68) 84),Z4704,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1735,Z5426,Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6610,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z282,Z3876,Z282,Z282⟩,⟨Z1205,Z5000,Z1205,Z1205⟩,⟨Z1961,Z5567,Z1961,Z1961⟩,⟨Z2779,(R Z6991 u128 128),Z2779,Z2779⟩⟩,⟨⟨Z507,Z4215,Z507,Z507⟩,⟨Z1396,Z5115,Z1396,Z1396⟩,⟨Z2233,(R (R Z5730 u39 39) u103 103),Z2233,Z2233⟩,⟨(R Z2967 u60 60),Z7235,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4467,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6082,Z2382,Z2382⟩,⟨(R Z3261 u128 128),(R Z7565 u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3639,Z7809,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1095,Z4919,Z1095,Z1095⟩,⟨(R Z1791 u39 39),Z5464,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2613 113),Z6889,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4055,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u84 Z1245 84),Z5025,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u8 Z2045 8),Z5607,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2828,(R Z7015 u128 128),Z2828,Z2828⟩⟩,⟨⟨Z537,Z4252,Z537,Z537⟩,⟨(R (R Z1439 u20 20) u60 60),Z5143,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2257 44),Z5779,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3024 u60 60),Z7320,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 Z781 16),Z4527,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1553,Z5253,Z1553,Z1553⟩,⟨(R u16 Z2451 16),Z6185,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3324,Z7634,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3733,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,Z4956,Z1135,Z1135⟩,⟨(R u44 Z1832 44),Z5495,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6921,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,⟨Z1321,Z5058,Z1321,Z1321⟩,⟨(R u109 Z2115 109),Z5649,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2851,(R Z7106 u128 128),Z2851,Z2851⟩⟩,⟨⟨Z561,Z4350,Z561,Z561⟩,⟨(R u124 Z1455 124),Z5164,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z5810,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7371,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4563,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5276,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2499 49),(R Z6400 u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3460,(R Z7666 u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z194,Z3827,Z194,Z194⟩,⟨Z1172,Z4977,Z1172,Z1172⟩,⟨Z1924,Z5536,Z1924,Z1924⟩,⟨Z2754,Z6963,Z2754,Z2754⟩⟩,⟨⟨Z485,Z4168,Z485,Z485⟩,⟨Z1358,Z5092,Z1358,Z1358⟩,⟨Z2182,Z5700,Z2182,Z2182⟩,⟨Z2882,Z7148,Z2882,Z2882⟩⟩,⟨⟨Z594,Z4402,Z594,Z594⟩,⟨(R u93 Z1487 93),Z5208,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z5853,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3205 u128 128),Z7514,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z926,(R (R Z4642 u39 39) u103 103),Z926,Z926⟩,⟨(R (R Z1655 u80 80) u128 128),Z5296,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2521 113),(R Z6489 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3528,(R Z7704 u128 128),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3538,(R Z7722 u128 128),(R u1 Z11 1)⟩,⟨(R Z959 u20 20),Z4652,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5303,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6546,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3850,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,Z4982,Z1190,Z1190⟩,⟨Z1945,Z5545,Z1945,Z1945⟩,⟨Z2768,Z6972,Z2768,Z2768⟩⟩,⟨⟨Z492,Z4182,Z492,Z492⟩,⟨Z1369,Z5098,Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z5712,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2892 u128 128),Z7163,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4418,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),Z5215,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z5868,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3211,(R Z7530 u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R Z7775 u128 128),(R u65 Z34 65)⟩,⟨(R u84 (R u68 Z1032 68) 84),Z4906,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨Z1752,Z5441,Z1752,Z1752⟩,⟨(R u49 Z2577 49),Z6676,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R u8 Z1217 8),Z5008,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1966,Z5579,Z1966,Z1966⟩,⟨Z2784,Z6997,Z2784,Z2784⟩⟩,⟨⟨Z512,(R (R Z4223 u39 39) u103 103),Z512,Z512⟩,⟨Z1408,Z5122,Z1408,Z1408⟩,⟨(R Z2238 u108 108),Z5743,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2983 124),(R Z7256 u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4506,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1527 93),Z5233,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R Z6100 u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3272,Z7588,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7836 u128 128),(R u65 Z70 65)⟩,⟨Z1111,Z4926,Z1111,Z1111⟩,⟨(R Z1813 u103 103),Z5472,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,Z6896,Z2626,Z2626⟩⟩,⟨⟨(R Z352 u103 103),Z4079,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1261 29),(R (R Z5032 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2067,Z5619,Z2067,Z2067⟩,⟨(R Z2837 u103 103),(R Z7035 u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z544,Z4326,Z544,Z544⟩,⟨(R u84 Z1444 84),(R (R Z5149 u39 39) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z5791 u39 39) u103 103),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z3031 124),Z7341,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4534,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1564 29),Z5259,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6246,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3339,Z7641,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1144,Z4962,Z1144,Z1144⟩,⟨Z1850,Z5505,Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R Z6931 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5064,Z1330,Z1330⟩,⟨Z2133,Z5665,Z2133,Z2133⟩,⟨Z2856,Z7124,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z566 16),Z4364,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1468 29),(R (R Z5170 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7388,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4608,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,Z5281,Z1604,Z1604⟩,⟨(R u113 Z2509 113),Z6449,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,Z7679,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z7733,(R u65 Z21 65)⟩,⟨(R u84 Z969 84),Z4670,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5309,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6565 u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3857,Z247,Z247⟩,⟨Z1197,Z4987,Z1197,Z1197⟩,⟨Z1949,Z5554,Z1949,Z1949⟩,⟨Z2772,Z6977,Z2772,Z2772⟩⟩,⟨⟨Z499,Z4195,Z499,Z499⟩,⟨Z1376,Z5104,Z1376,Z1376⟩,⟨(R u44 Z2197 44),Z5721,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2927 113),(R Z7187 u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4438 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5220,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z6050,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3235,Z7540,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,Z7785,(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z4910,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,Z5455,Z1760,Z1760⟩,⟨(R u49 Z2588 49),(R Z6700 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3886,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1231,Z5014,Z1231,Z1231⟩,⟨Z1971,Z5598,Z1971,Z1971⟩,⟨Z2796,Z7004,Z2796,Z2796⟩⟩,⟨⟨Z522,Z4236,Z522,Z522⟩,⟨Z1413,(R (R Z5130 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u44 Z2244 44),Z5752,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z2987 124),(R Z7271 u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4518,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6122,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3279,Z7599,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1118,Z4931,Z1118,Z1118⟩,⟨Z1818,Z5480,Z1818,Z1818⟩,⟨(R Z2651 u20 20),Z6906,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z4090 u39 39) u103 103),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u93 Z1292 93),Z5041,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5631 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2841,Z7056,Z2841,Z2841⟩⟩,⟨⟨Z550,Z4334,Z550,Z550⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5155,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2300 45),Z5796,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3035 124),(R Z7352 u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4540,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1568 29),Z5263,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6362,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3422,Z7648,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3795,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1148,Z4967,Z1148,Z1148⟩,⟨(R u68 Z1857 68),Z5521,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2719 113),Z6953,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z471,Z4146,Z471,Z471⟩,⟨Z1345,Z5068,Z1345,Z1345⟩,⟨(R u44 Z2152 44),Z5675,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2865,Z7131,Z2865,Z2865⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4370,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u29 Z1473 29),Z5174,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7493,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4627 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1624,(R (R Z5286 u39 39) u103 103),Z1624,Z1624⟩,⟨(R u113 Z2513 113),Z6458,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,(R Z7687 u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7742,(R u65 Z25 65)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z4694,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1723,(R (R Z5423 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6582,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3873,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1201,(R (R Z4994 u39 39) u103 103),Z1201,Z1201⟩,⟨Z1956,(R (R Z5562 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2776,Z6984,Z2776,Z2776⟩⟩,⟨⟨Z503,Z4211,Z503,Z503⟩,⟨Z1389,Z5109,Z1389,Z1389⟩,⟨Z2230,(R (R Z5726 u39 39) u103 103),Z2230,Z2230⟩,⟨Z2942,Z7227,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z684 16),Z4454,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u29 Z1502 29),Z5224,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z6070,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3258 u128 128),Z7544,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3632,(R Z7795 u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u93 Z1082 93),Z4914,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,Z5460,Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6885,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4050,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u84 Z1238 84),Z5022,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2030,Z5603,Z2030,Z2030⟩,⟨Z2818,Z7011,Z2818,Z2818⟩⟩,⟨⟨Z534,Z4247,Z534,Z534⟩,⟨Z1425,(R (R Z5140 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u44 Z2251 44),(R (R Z5766 u39 39) u103 103),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3018,(R Z7289 u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4523 u39 39) u103 103),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1535 93),Z5246,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2433 u103 103),Z6154,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3290 u60 60),(R Z7626 u128 128),(R Z3290 u60 60),(R Z3290 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1131,Z4936,Z1131,Z1131⟩,⟨Z1824,(R (R Z5487 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u124 Z2659 124),Z6912,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4095,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1309,Z5052,Z1309,Z1309⟩,⟨(R Z2082 u72 72),Z5645,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2846,Z7087,Z2846,Z2846⟩⟩,⟨⟨Z557,Z4343,Z557,Z557⟩,⟨(R u124 Z1452 124),Z5160,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2310 45),Z5806,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3087 124),Z7362,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4558 u39 39) u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1582 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),Z6372,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3455,Z7658,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3813,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1167,Z4972,Z1167,Z1167⟩,⟨(R u45 Z1879 45),Z5527,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2748,Z6960,Z2748,Z2748⟩⟩,⟨⟨Z481,Z4156,Z481,Z481⟩,⟨Z1355,Z5088,Z1355,Z1355⟩,⟨Z2172,(R (R Z5686 u39 39) u103 103),Z2172,Z2172⟩,⟨Z2872,(R Z7144 u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4390 u39 39) u103 103),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1484 93),Z5183,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R (R Z5833 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3181,Z7507,Z3181,Z3181⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4634 u39 39) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1643,(R (R Z5291 u39 39) u103 103),Z1643,Z1643⟩,⟨(R u113 Z2517 113),Z6477,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,(R Z7696 u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3585,(R Z7758 u128 128),(R u65 Z29 65)⟩,⟨(R u84 (R u68 Z1027 68) 84),Z4714,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1736,Z5427,Z1736,Z1736⟩,⟨(R u113 Z2557 113),(R Z6626 u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z283,Z3877,Z283,Z283⟩,⟨(R u8 Z1209 8),Z5003,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1962,Z5571,Z1962,Z1962⟩,⟨Z2780,Z6992,Z2780,Z2780⟩⟩,⟨⟨Z508,Z4218,Z508,Z508⟩,⟨Z1402,Z5116,Z1402,Z1402⟩,⟨Z2234,(R (R Z5731 u39 39) u103 103),Z2234,Z2234⟩,⟨(R Z2970 u60 60),(R Z7237 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4472,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1507 29),Z5228,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6086,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3263,Z7567,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z7811 u128 128),(R u65 Z66 65)⟩,⟨Z1101,Z4920,Z1101,Z1101⟩,⟨Z1799,(R (R Z5465 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z6891,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4056,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1251 u72 72),Z5027,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u8 Z2046 8),Z5611,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2831,Z7022,Z2831,Z2831⟩⟩,⟨⟨Z539,Z4314,Z539,Z539⟩,⟨Z1440,Z5144,Z1440,Z1440⟩,⟨(R u44 Z2260 44),Z5782,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3026 124),Z7324,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4528,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1554 29),Z5254,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u44 Z2452 44),Z6186,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3325,Z7635,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3735,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1136,Z4957,Z1136,Z1136⟩,⟨(R u44 Z1835 44),Z5499,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 Z2671 124),Z6924,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4119,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z5059,Z1322,Z1322⟩,⟨(R u109 Z2116 109),Z5652,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2852,Z7110,Z2852,Z2852⟩⟩,⟨⟨Z562,Z4352,Z562,Z562⟩,⟨(R u84 Z1456 84),(R (R Z5165 u39 39) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2315 109),Z5816,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7376 u128 128),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4587,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),Z6402,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,Z7673,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3829,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1177,Z4978,Z1177,Z1177⟩,⟨Z1936,Z5537,Z1936,Z1936⟩,⟨Z2757,Z6965,Z2757,Z2757⟩⟩,⟨⟨Z486,Z4170,Z486,Z486⟩,⟨Z1359,Z5093,Z1359,Z1359⟩,⟨(R Z2183 u108 108),Z5701,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2885,(R Z7151 u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u68 Z599 68),Z4404,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1488 93),Z5210,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z5855,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3206 u128 128),(R Z7521 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z934,(R (R Z4643 u39 39) u103 103),Z934,Z934⟩,⟨(R (R Z1656 u80 80) u128 128),Z5297,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2522,(R Z6490 u128 128),Z2522,Z2522⟩,⟨Z3530,Z7706,Z3530,Z3530⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26090 ok26090)
