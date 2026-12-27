import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 127557308317744) (lf 57349)) (node (lf 85837127663780156267462668) (lf 105563317338136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309023) (lf 8855337980866691924032) (lf 4228309023) (lf 4228309023)) (node (lf 133056612319460) (lf 114362363895876) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 84122371432583) (lf 3547567) (lf 84122371432583) (lf 84122371432583)) (node (lf 127554490237064) (lf 105563585773596) (lf 127554490237064) (lf 127554490237064)) (node (lf 110514274869385) (lf 738675560167014408) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 891787497708060680) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 3187075) (lf 96216999387271) (lf 96216999387271)) (node (lf 11216124835161333678096) (lf 116558836432926) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16309199059) (lf 10403086356) (lf 16309199059) (lf 16309199059)) (node (lf 1153054011731804368) (lf 107762072190996) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7822230220957885309074) (lf 100065222246416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405158271937314840) (lf 9371810776238875213870) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056413) (lf 17181925504) (lf 2056413) (lf 2056413)) (node (lf 2056315) (lf 15570108464) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 9445624779629170049080) (lf 1409392645)) (node (lf 999903581552459918) (lf 116558433779736) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 70922862534705) (lf 9371909865326282195008) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906676933) (lf 1071965573368102982) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3539277) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 9371900838335818137628) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560226109437932765320) (lf 1130484879725854732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307497500845) (lf 8707908112678497615880) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225005488064806924) (lf 83572547584016) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832804037) (lf 1071941933398343700) (lf 14832804037) (lf 14832804037)) (node (lf 1675403389523623988) (lf 8781541973183208931348) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 100615582834835) (lf 116557896908816) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 100067638165556) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 1130504672680280102) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099197104318) (lf 130855037943876) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 9445804930211334963268) (lf 13221798021)) (node (lf 15369281669) (lf 6420241642551826022428) (lf 15369281669) (lf 15369281669)) (node (lf 55531042086981) (lf 131955086458956) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 1130534363923857512) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 3514795) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026184060971) (lf 95668115193886) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871693) (lf 114359612309516) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192058031) (lf 135249326424076) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 6346391609265000529936) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 109962706092076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577650887) (lf 1044920335768289302) (lf 16577650887) (lf 16577650887)) (node (lf 13798732086115580952630) (lf 135249997512726) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7896026202252887867526) (lf 6420178589958019465240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 1474612) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 1153059504457252902) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 17181573248) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 1153051260938616940) (lf 10134610055)) (node (lf 15503515783) (lf 7084360458003596869660) (lf 15503515783) (lf 15503515783)) (node (lf 1468229559387742214) (lf 9372026969911710318676) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1621353597059760200) (lf 936830095480487944) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 9371765731446508404766) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724066449) (lf 747682759824424974) (lf 114912724066449) (lf 114912724066449)) (node (lf 70926084186217) (lf 107761669537806) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 99516071190675) (lf 7527055287578597376016) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091751) (lf 7379508373079091216430) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745097) (lf 13154607172) (lf 1745097) (lf 1745097)) (node (lf 2023669) (lf 9445795897723312766998) (lf 2023669) (lf 2023669))) (node (node (lf 10268876937) (lf 7379481339386699038744) (lf 10268876937) (lf 10268876937)) (node (lf 4094074909) (lf 109963377180726) (lf 4094074909) (lf 4094074909)) (node (lf 17248821471) (lf 882806692436803640) (lf 17248821471) (lf 17248821471)) (node (lf 3293449) (lf 828753594659766310) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 1062977062656868400) (lf 1106053)) (node (lf 990895282651873428) (lf 105563317338136) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341855) (lf 112163071557696) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 1071964473856475204) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432581) (lf 3293509) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 109961632350236) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 882790748243132424) (lf 15638012103) (lf 15638012103)) (node (lf 15772246187) (lf 1152996279987863560) (lf 15772246187) (lf 15772246187))) (node (node (lf 6420178585566483398790) (lf 3383707) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7717953587) (lf 131951999451166) (lf 7717953587) (lf 7717953587)) (node (lf 16309182611) (lf 747682760227078164) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 129752305074196) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 8855301925681393827856) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 7822338317239982850094) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 828752501791981604) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 17180917808) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 9445795916415010439224) (lf 4630683653)) (node (lf 55528894341157) (lf 9372026936926361485336) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806492703664705601584) (lf 139650862661696) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15369543845) (lf 1107994370387132486) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 131951865233436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1486246156249423882) (lf 16845471756) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 1080994218401956012) (lf 9445804897225986129928) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 114908697059465) (lf 9371630615761105649680) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 7896026213243641315372) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416725) (lf 16845553686) (lf 16443416725) (lf 16443416725)) (node (lf 16443547829) (lf 1107999867475509268) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615582834823) (lf 139647641436176) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515673) (lf 9371765743541136310324) (lf 1515673) (lf 1515673)) (node (lf 15101305037) (lf 1130512369261789222) (lf 15101305037) (lf 15101305037)) (node (lf 70927023743041) (lf 13960265798) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 1098992671576195142) (lf 2617319431)) (node (lf 125906229436549) (lf 7527046286976412385308) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565910847266820) (lf 1736788) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15638257831) (lf 1130534364192292972) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093899) (lf 3309923) (lf 112710479093899) (lf 112710479093899)) (node (lf 25841409253391) (lf 9371729702649489375262) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301325) (lf 1130533258238197772) (lf 121510062301325) (lf 121510062301325)) (node (lf 1144046262788374758) (lf 828739301008605196) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7748434236364146507923) (lf 6420241635954756255760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 116559775957036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1130537656955863062) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 114359276011542) (lf 17114783975) (lf 17114783975))) (node (node (lf 13745439023113) (lf 86871619387416) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 9371900851529957670964) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 108862053597232) (lf 17114587351) (lf 17114587351)) (node (lf 3260675) (lf 135255500439656) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 9445804952201567518828) (lf 13355901063)) (node (lf 12416508069) (lf 7822230220953321111580) (lf 12416508069) (lf 12416508069)) (node (lf 126457260597382) (lf 131956428636256) (lf 126457260597382) (lf 126457260597382)) (node (lf 132506789404873) (lf 9127198728) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046286980775231620) (lf 3457393) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959233624260750) (lf 8855301933377975222302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085524113) (lf 1130504671069667342) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577380161132323242032) (lf 130851414065166) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 117110136283283) (lf 95667175669776) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 7084369475098456277038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843353) (lf 1704091) (lf 1843353) (lf 1843353)) (node (lf 2023657) (lf 13959987236) (lf 2023657) (lf 2023657))) (node (node (lf 1269787) (lf 7084360455804573614104) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 116560447045686) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 114361558589496) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 891813885987192880) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 1071986461069115440) (lf 1204359)) (node (lf 10551960982613777399830) (lf 112160387203096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 1572928) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 1130538759554515012) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268844169) (lf 3227975) (lf 10268844169) (lf 10268844169)) (node (lf 11611234443) (lf 117658213859356) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 114359612276744) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429734148749317144620) (lf 8707745983091911983112) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 783713206245908614) (lf 3539327) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12148170899) (lf 8855220876281263800364) (lf 12148170899) (lf 12148170899)) (node (lf 64327672045637) (lf 882790749048438804) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 7305658332095684329492) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650343447) (lf 109960827043856) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 131953073193006) (lf 12416639129) (lf 12416639129)) (node (lf 1728667) (lf 1044925283906158628) (lf 1728667) (lf 1728667)) (node (lf 115457138711704186634616894) (lf 127555697705016) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 1062963874422947908) (lf 10000343173)) (node (lf 1315106069726666756) (lf 6641539521041959993372) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1153027620231151800) (lf 139651399532616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 138004548681836) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957921293) (lf 3359067) (lf 24740957921293) (lf 24740957921293)) (node (lf 846771849111306380) (lf 7084324430306089467934) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 85221546786828) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 9395634188) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 936828446616682632) (lf 6641530507245635469328) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 99517816152213) (lf 105564659515436) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003799) (lf 85222217875478) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 101165136543766) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 7084252369413516525592) (lf 118209782145171) (lf 118209782145171)) (node (lf 1007677) (lf 7896071253637961613364) (lf 1007677) (lf 1007677)) (node (lf 14832738461) (lf 1130531060959739942) (lf 14832738461) (lf 14832738461)) (node (lf 17249067233) (lf 134153707094086) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 9445777909713082318918) (lf 4764852231)) (node (lf 1324114369164197927) (lf 94568469331996) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1026937276964864197) (lf 139652339056726) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16577781959) (lf 1130538762373087342) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787525) (lf 3228009) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122169894) (lf 8855247890182446678046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 1130537656284774412) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 936849886958518284) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190509587) (lf 7527046280379342618640) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772698647) (lf 139649520484396) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761493) (lf 11141341222) (lf 1761493) (lf 1761493)) (node (lf 16577781943) (lf 936849887629606934) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261021641035644936) (lf 9371657641756916432920) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2056363) (lf 9372026952319524274228) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 127553751547952) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 135255903092846) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13745036271623) (lf 3277117) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637880999) (lf 9371756723147742019612) (lf 15637880999) (lf 15637880999)) (node (lf 57729259987013) (lf 698134917183275016) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 13959757832) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 17043571204103) (lf 3342709) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737416622097) (lf 7822338308443889827870) (lf 35737416622097) (lf 35737416622097)) (node (lf 1008921229187940496) (lf 1130512367651176462) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507192074449) (lf 1153035863346642958) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516071190661) (lf 7527082309176361648144) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 7896026214343152943150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 15838961772) (lf 761939) (lf 761939)) (node (lf 17248985273) (lf 11140464678) (lf 17248985273) (lf 17248985273))) (node (node (lf 221195) (lf 8264952076524132401176) (lf 221195) (lf 221195)) (node (lf 12684992669) (lf 139650191573046) (lf 12684992669) (lf 12684992669)) (node (lf 942187) (lf 1071957876786708536) (lf 942187) (lf 942187)) (node (lf 3162383) (lf 114362363183152) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 872488965) (lf 3359007) (lf 936856486981173304) (lf 872488965)) (node (lf 122606218043535) (lf 117657945423896) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 116561118134336) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 138002669551686) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3244363) (lf 1006739467) (lf 1006739467)) (node (lf 1053937981860438154) (lf 7896161312436369653788) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595131529) (lf 1153006725885853704) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 1044949471886901256) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854093) (lf 6641512492847125954576) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308920467) (lf 7527082324569524437036) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262509879316) (lf 114359612375060) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 64329148440629) (lf 936856484565254164) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 47830836371475) (lf 117657408552976) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703129) (lf 116559910174766) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810525) (lf 1098968479434702884) (lf 1810525) (lf 1810525)) (node (lf 141304358887647) (lf 108864805060676) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 1153035866970521668) (lf 11074117765)) (node (lf 11611185285) (lf 7822131141761518780444) (lf 11611185285) (lf 11611185285)) (node (lf 140750441906360) (lf 139651667968076) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927751) (lf 138005085552756) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143932933) (lf 3408225) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 94568603549726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 882790748511567884) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143666995246) (lf 13959790604) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1204243) (lf 7822122127965194256400) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 105564659515436) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650899) (lf 1130511268676403222) (lf 16577650899) (lf 16577650899)) (node (lf 13798732086116386390102) (lf 127553416003606) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118209782145159) (lf 7895909108658213191704) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 112162266251316) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 1130537658029604902) (lf 8523620447) (lf 8523620447)) (node (lf 17248952513) (lf 15839395948) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 1071984268622545000) (lf 9597689991)) (node (lf 11745419399) (lf 8855220867485170778140) (lf 11745419399) (lf 11745419399)) (node (lf 1026937276964839556) (lf 2080894) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 3195245) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 7527091324072197799966) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 1130485979371716622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946225) (lf 8781713105571002810380) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 29139004465157) (lf 9371720687753653223440) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 117659287601196) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761481) (lf 1007664) (lf 1761481) (lf 1761481)) (node (lf 140204310323415) (lf 1062963871335940118) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 84122774184073) (lf 94568200896536) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 105565330604086) (lf 4362575925) (lf 4362575925)) (node (lf 1585337444088922204) (lf 138004682096688) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3178761) (lf 140753998184566) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205138888510980100) (lf 3440961) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637717129) (lf 9371765730346996776988) (lf 15637717129) (lf 15637717129)) (node (lf 12101532526851584983048) (lf 698140414741495816) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1974505) (lf 134149546344456) (lf 1974505) (lf 1974505))) (node (node (lf 9961448974183116652550) (lf 3277175) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62126769446957) (lf 117658348077086) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609772716176) (lf 1071941932995690510) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419314385) (lf 8707538824106122330132) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 117110136348821) (lf 98965710602256) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813337) (lf 7822284274044454305838) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608356753915930) (lf 16846323828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248886969) (lf 12348489776) (lf 17248886969) (lf 17248886969))) (node (node (lf 1269899) (lf 7527091320773662916632) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 117659958689846) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 1130538758749208632) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 1153029265336860720) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90117) (lf 3277079) (lf 129756331606064) (lf 90117)) (node (lf 103914386137229) (lf 7822284261949826400280) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341879) (lf 109964048269376) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 138002669535300) (lf 1876069) (lf 1876069))) (node (node (lf 9731907719) (lf 3178821) (lf 9731907719) (lf 9731907719)) (node (lf 1044936279761125512) (lf 9371810766343270563868) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14027399367) (lf 747682759421771784) (lf 14027399367) (lf 14027399367)) (node (lf 15906726091) (lf 114358336487432) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 3219847) (lf 96217938927759) (lf 96217938927759)) (node (lf 11216124835161333661712) (lf 9371900839435329765406) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14295916691) (lf 16845537300) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011597586640) (lf 108861583835156) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7822230218758660702340) (lf 9371765723749927010320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719541) (lf 109962840309806) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 747687708499165220) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 15838576688) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 1044949475108126776) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 117657945423896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 123158187999296) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 1130534361642156102) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3391829) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 8855401011470265925660) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 698140415009931276) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152652) (lf 9445777875628221857800) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1225005488064790536) (lf 7822104113566684741648) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 64325255864357) (lf 9371756731943835041836) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832803989) (lf 1098963531162615828) (lf 14832803989) (lf 14832803989)) (node (lf 16443662549) (lf 1044949472692207636) (lf 16443662549) (lf 16443662549))) (node (node (lf 87421443301511) (lf 9371900831738748370960) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526425) (lf 7822239241346715402292) (lf 12953526425) (lf 12953526425)) (node (lf 6241820701) (lf 882796796832153638) (lf 6241820701) (lf 6241820701)) (node (lf 9408965512754617893054) (lf 134153572876356) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3457325) (lf 1044949476047650886) (lf 1105927)) (node (lf 99517413499013) (lf 6641602571436743295004) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412128261) (lf 139651667968076) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 1099005862830047336) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 3539297) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 7822203200455068467230) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 138002669076492) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203907735727) (lf 140746884644876) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 7526983229984559317008) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 7822338316140471222316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430036119) (lf 1130531059885998102) (lf 14430036119) (lf 14430036119)) (node (lf 17114783987) (lf 140747555733526) (lf 17114783987) (lf 17114783987))) (node (node (lf 7896026205551489900678) (lf 6641539518842936737816) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564843) (lf 139650057355316) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 138001057775664) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 129757942218856) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 8781713156148537688168) (lf 11208351879)) (node (lf 100617059360903) (lf 7379508363183486566428) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 139652204838996) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551800392) (lf 82472499068936) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7526974222789667537028) (lf 3309935) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071952929991475342) (lf 105563719991326) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132506252353741) (lf 1130494775464869902) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695729) (lf 108861181181966) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108257235091) (lf 95667175669776) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 7822230230848925761582) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745049) (lf 16845930564) (lf 1745049) (lf 1745049)) (node (lf 16577896633) (lf 11006246948) (lf 16577896633) (lf 16577896633))) (node (node (lf 12416393365) (lf 95667712540696) (lf 12416393365) (lf 12416393365)) (node (lf 4094009373) (lf 109963377180726) (lf 4094009373) (lf 4094009373)) (node (lf 15101305041) (lf 1130511270958104632) (lf 15101305041) (lf 15101305041)) (node (lf 3326217) (lf 1107976775717486630) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 1071984262045827120) (lf 1138821)) (node (lf 990895282651873420) (lf 9371810764144247308312) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575607) (lf 116561118134336) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 1130534361507938372) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731907717) (lf 3342661) (lf 9731907717) (lf 9731907717)) (node (lf 3154485291) (lf 7822338307344378200092) (lf 3154485291) (lf 3154485291)) (node (lf 13490512009) (lf 1130511267736879112) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 936849886690082824) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 711647915559436422) (lf 3408255) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7717969971) (lf 139648580960286) (lf 7717969971) (lf 7717969971)) (node (lf 1089988771796639890) (lf 1130494775867523092) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16443662547) (lf 130851816718356) (lf 16443662547) (lf 16443662547))) (node (node (lf 17044108140563) (lf 105562780467216) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526455) (lf 112161863598126) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 882795697320525860) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 107764488110136) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 936857587298123844) (lf 4630814725)) (node (lf 55528894275589) (lf 139648178307096) (lf 55528894275589) (lf 55528894275589)) (node (lf 11806492703664705568816) (lf 131954818023496) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9003074085041038983332) (lf 1153030366660919366) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 9372026939125384740892) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 738675560435449868) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 78074720927756) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114908697043081) (lf 5829873768000938803216) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 100067101294636) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 738675561106538518) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443416757) (lf 9445795896623801139220) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782161559) (lf 5829873772398985314328) (lf 118209782161559) (lf 118209782161559)) (node (lf 516157) (lf 7527136372163099492404) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 114360350629926) (lf 15101304989) (lf 15101304989)) (node (lf 70927023611969) (lf 127556637229126) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 1107999870830952518) (lf 4764803079)) (node (lf 1026919682631049348) (lf 94568469331996) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565911115702276) (lf 139652204838996) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16577847527) (lf 1130537662727225452) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 3342691) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026049810447) (lf 7084360459103108497438) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323533) (lf 1071941932861472780) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080995317913796782) (lf 114358604922892) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 6641602564839673528336) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 117659287601196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 1130538756467507222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 1044917583901753366) (lf 17114783959) (lf 17114783959))) (node (node (lf 31337759301653) (lf 7895918115857467949080) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466523) (lf 117659824472116) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 138001997414448) (lf 14967038111) (lf 14967038111)) (node (lf 3293443) (lf 140753058660456) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 13356032135) (lf 13356032135)) (node (lf 11208532105) (lf 7896017197248293535772) (lf 11208532105) (lf 11208532105)) (node (lf 1035945575462789254) (lf 139653010145376) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1908967) (lf 101164197019656) (lf 1908967) (lf 1908967))) (node (node (lf 7527046286980976582788) (lf 3482023) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737416622125) (lf 105563719991326) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178546321) (lf 882790748645785614) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107241) (lf 135249460641806) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321931657349) (lf 9371729694952907980816) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 7379517380278345973806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1646745) (lf 2056400) (lf 1646745) (lf 1646745)) (node (lf 2023609) (lf 129753378816036) (lf 2023609) (lf 2023609))) (node (node (lf 237595) (lf 7379508360984463310872) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 117659958689846) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 138002669436984) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 1062950674377408560) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 1153051255569743920) (lf 1204363)) (node (lf 10551960982613777399822) (lf 7896125281440327368728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 139650862661696) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 1153029267149291588) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490069641) (lf 3293511) (lf 13490069641) (lf 13490069641)) (node (lf 15772000427) (lf 131951865233436) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 1130531058946473992) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016382146554406048989228) (lf 9445615746041636225032) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783713206178758790) (lf 5756068777307456864272) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308936883) (lf 95669054717996) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 1130511268542185492) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 891794094777827348) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830836387863) (lf 9371846788543219826704) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515703) (lf 1425454) (lf 1515703) (lf 1515703)) (node (lf 2056395) (lf 1062939682415673380) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186097745982) (lf 129754720993336) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11074084997) (lf 3227943) (lf 1071971073677705284) (lf 11074084997)) (node (lf 1315106070263537668) (lf 6715326497336932417564) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1153027620231151800) (lf 116561923440716) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 130855843618926) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143965709) (lf 3391835) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674276) (lf 94568603549726) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 137998104920076) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 101164465455116) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114358941237388) (lf 6715317483540607893520) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702322573477) (lf 7822284272944942678060) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 137998776008726) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260759) (lf 107762206408726) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100615985488007) (lf 7379400274593406222360) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 105565196386356) (lf 516139) (lf 516139)) (node (lf 1008927826794610844) (lf 1130533259983028262) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 17249067201) (lf 135253218738246) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2617434119) (lf 3244337) (lf 8781713137456840015942) (lf 2617434119)) (node (lf 1324114368627269638) (lf 9371720694350722990108) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 954875284611965060) (lf 1835104) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16577781927) (lf 1153052356893474926) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293082253) (lf 3260777) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957880799342247591950) (lf 98966650126366) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132676) (lf 1107970729880502284) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 8707691942095406694412) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 94567664025616) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 7896161321232462676012) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150809) (lf 16845684774) (lf 14430150809) (lf 14430150809)) (node (lf 16577650871) (lf 936856484699471894) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261038683667218452) (lf 6641602569237720039448) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2056347) (lf 139650057355316) (lf 2056347) (lf 2056347)) (node (lf 1585337444088922204) (lf 138004279394352) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3482023) (lf 140753461313646) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637733513) (lf 100066027552796) (lf 15637733513) (lf 15637733513)) (node (lf 40136939708425) (lf 698136016694919176) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145189) (lf 127552476479496) (lf 16175145189) (lf 16175145189))) (node (node (lf 25840603766799) (lf 3162487) (lf 25840603766799) (lf 25840603766799)) (node (lf 62126769446959) (lf 7896125284738862252062) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080978823225868432) (lf 114359612325902) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419363537) (lf 8781713106670514438158) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 117110136316053) (lf 98965710602256) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 100067235512366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 16846258284) (lf 1007709) (lf 1007709)) (node (lf 2007273) (lf 13960003622) (lf 2007273) (lf 2007273))) (node (node (lf 1286299) (lf 98966247473176) (lf 1286299) (lf 1286299)) (node (lf 864795044384964764) (lf 7896161326730020814902) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1594336947366314084) (lf 1130534360702631992) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3244303) (lf 1044942872669356080) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1409359877) (lf 3408159) (lf 9076680890955053170744) (lf 1409359877)) (node (lf 855771350710796430) (lf 1245208) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 9371900858127027437632) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 1044943975603830854) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033287691) (lf 3293515) (lf 5033287691) (lf 5033287691)) (node (lf 1417261) (lf 8265096193911231774748) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 698136016963354636) (lf 15638077641) (lf 15638077641)) (node (lf 132507057823949) (lf 1071971069651173384) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 26939175854089) (lf 6715299469142098378768) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089971177462849682) (lf 98967589650476) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14295916741) (lf 138002669142036) (lf 14295916741) (lf 14295916741)) (node (lf 1675403390463279156) (lf 9076680871163843870740) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 47832447049751) (lf 131951059927056) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 117659421818926) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 1130537657895387172) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 13960249412) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 8707908145663846449220) (lf 13221601413)) (node (lf 15369347237) (lf 8855148809891132719132) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 116561923440716) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 135253890130038) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763625100) (lf 9371720695450234617886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323595) (lf 1130511268005314572) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203907735787) (lf 127552744914956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1543675923) (lf 8855139796094808195088) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 9371810775139363586092) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134423) (lf 891797948437413910) (lf 14430134423) (lf 14430134423)) (node (lf 13798732086116386390070) (lf 129752439291926) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 6715326495144419672198) (lf 8264843990133075312664) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548459) (lf 117659824472116) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 1107976778201088038) (lf 6510338079) (lf 6510338079)) (node (lf 17248821441) (lf 15973613678) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 1099005866386817128) (lf 10134560903)) (node (lf 15503581351) (lf 95667980976156) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 117661971955796) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 6789032397843495747592) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093893) (lf 3244397) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971407) (lf 100066161770526) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 10403037198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 70926084202601) (lf 81373390077966) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 46731190509573) (lf 6715398548333900709904) (lf 46731190509573) (lf 46731190509573)) (node (lf 93694038668630720082395158) (lf 131952938975276) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761433) (lf 2056240) (lf 1761433) (lf 1761433)) (node (lf 140204310192311) (lf 1098992668354969622) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101715094462613) (lf 7822194189957278826520) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 7822284278442500816950) (lf 4362575917) (lf 4362575917)) (node (lf 193522637217886) (lf 138005084799024) (lf 193522637217886) (lf 193522637217886)) (node (lf 3211529) (lf 828752495148138532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205143286557491204) (lf 3473729) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637880969) (lf 105563585773596) (lf 15637880969) (lf 15637880969)) (node (lf 114912455614661) (lf 1130485978969063432) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908937) (lf 135249057988616) (lf 1908937) (lf 1908937))) (node (node (lf 87420906365067) (lf 3309943) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695672337) (lf 131951999451166) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 1130534357884059662) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 91269397528596) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117110136283269) (lf 9371756716550672252944) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558553) (lf 7896071250339426730030) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 16510050422) (lf 1827037) (lf 1827037)) (node (lf 2105529) (lf 13153894448) (lf 2105529) (lf 2105529))) (node (node (lf 10478164980977407000588) (lf 7896026202248525037592) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 9371909859828724056118) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 1153022670079524920) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 114362497417264) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90119) (lf 3326231) (lf 130855843250224) (lf 90119)) (node (lf 846763051944411276) (lf 7896071238244798824472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 112163071557696) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 1044942876092203076) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268778631) (lf 3195205) (lf 10268778631) (lf 10268778631)) (node (lf 127555698213000) (lf 109961632350236) (lf 127555698213000) (lf 127555698213000)) (node (lf 128107132035271) (lf 85221278351368) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 1044909887320358920) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 3416479) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 117658348077086) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 738675560972320788) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 13959856148) (lf 1990771) (lf 1990771))) (node (node (lf 7822230220957683957892) (lf 7379562399781945344016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 8855337970971087274030) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 90170355744804) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 15972810800) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 1098992670636671032) (lf 4630618117)) (node (lf 1351717) (lf 9371909843336049639448) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 131954281152576) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 1098987171132375110) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3424597) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 117658213859356) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 1130485979237498892) (lf 7181279307) (lf 7181279307)) (node (lf 1080994218402152620) (lf 8781713103371979554824) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 79724190736521) (lf 8855121781696298680336) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 100067101294636) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416773) (lf 1130538756333289492) (lf 16443416773) (lf 16443416773)) (node (lf 16443662517) (lf 1062963871201722388) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985504407) (lf 131951059927056) (lf 100615985504407) (lf 100615985504407)) (node (lf 1581241) (lf 7896026217641687826484) (lf 1581241) (lf 1581241)) (node (lf 6241755165) (lf 1130511269750145062) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 135253084520516) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006706695) (lf 3522861) (lf 1062963874557165638) (lf 1006706695)) (node (lf 125906229502117) (lf 6715389547731715719196) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505150469) (lf 117661971955796) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577798375) (lf 1108013062084804712) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787531) (lf 3162467) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060967) (lf 7895990176750040891422) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 1044920335097200652) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 6789140486433576091660) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013723795) (lf 86871082516496) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 8855355984270085161004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650839) (lf 1071941933532561430) (lf 16577650839) (lf 16577650839)) (node (lf 16577880279) (lf 747680004737122326) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026205551422750854) (lf 6715326495137909162008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 7896161325630509187124) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 107762541953072) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 130857453863016) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3178809) (lf 9445795942803289505896) (lf 13355835527)) (node (lf 127005875364007) (lf 7527082315773431414812) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200129735) (lf 131955757547606) (lf 126458200129735) (lf 126458200129735)) (node (lf 1621357445551784008) (lf 936831194992132104) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7527046280383705464964) (lf 3342703) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664260750) (lf 7822284265248361283614) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709085556881) (lf 85221681004558) (lf 123709085556881) (lf 123709085556881)) (node (lf 70926084186161) (lf 13959806990) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 99516339626131) (lf 7822203192758487072784) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418967) (lf 98967723868206) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843401) (lf 13288824902) (lf 1843401) (lf 1843401)) (node (lf 2105591) (lf 101166076067876) (lf 2105591) (lf 2105591))) (node (node (lf 12416393353) (lf 95667712540696) (lf 12416393353) (lf 12416393353)) (node (lf 11658630518499183001628) (lf 7896125297933001785398) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 17248821457) (lf 891813891691561016) (lf 17248821457) (lf 17248821457)) (node (lf 3358987) (lf 1062963872409681958) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1108013059601662000) (lf 1204357)) (node (lf 8117414155484147122316) (lf 7822320290746845429784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 117660629778496) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 1098986071620747332) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268778629) (lf 3162439) (lf 10268778629) (lf 10268778629)) (node (lf 10994736874783114616842) (lf 112160655638556) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 128106595147913) (lf 891797947497889800) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 9445561702846107680776) (lf 1941613) (lf 1941613))) (node (node (lf 783705509597364358) (lf 3441023) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11289920813158069854226) (lf 7527055302971760164908) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1744981) (lf 85222083657748) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 135249863294996) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238247673875) (lf 9371810759746200797200) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115288719513) (lf 116559910174766) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 891802896575283236) (lf 1728715) (lf 1728715)) (node (lf 70927023792239) (lf 108863999754296) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 78582687194285503361908741) (lf 3326245) (lf 9445624786226239815748) (lf 78582687194285503361908741)) (node (lf 1315079681447600132) (lf 6346391615862070296604) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 11806492703664571351088) (lf 1638472) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1892455) (lf 1153059506604736582) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888523) (lf 3490135) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812884133) (lf 139648446742556) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 1130493675819008012) (lf 13758980235) (lf 13758980235)) (node (lf 1080994217999302828) (lf 936830095748923404) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 79724123619464) (lf 6346382602065745772560) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 9371765739143089799212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 747682760361295894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 90170020102166) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488019) (lf 6346382606463792283672) (lf 100615985488019) (lf 100615985488019)) (node (lf 499763) (lf 105565196386356) (lf 499763) (lf 499763)) (node (lf 14832804045) (lf 138002669289510) (lf 14832804045) (lf 14832804045)) (node (lf 70926084087873) (lf 129755660517446) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1543626759) (lf 3506479) (lf 1153035867104739398) (lf 1543626759)) (node (lf 1368103) (lf 7895981168451274506268) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 131955757547606) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 1130537662861443182) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 3178857) (lf 86321394720901) (lf 86321394720901)) (node (lf 34637770711055) (lf 7527082316872943042590) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629957) (lf 1130534357749841932) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144046262788374702) (lf 1152998479011119116) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 15944596496403) (lf 7084324422609508073488) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 131952938975276) (lf 1499191) (lf 1499191)) (node (lf 15101255893) (lf 11007123492) (lf 15101255893) (lf 15101255893)) (node (lf 17114783927) (lf 1071939182068629526) (lf 17114783927) (lf 17114783927))) (node (node (lf 31337759301641) (lf 8855148807692109463576) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056371) (lf 9371909858729212428340) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 13959913520) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 135255768875116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3473723) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637733541) (lf 8855247889082935050268) (lf 15637733541) (lf 15637733541)) (node (lf 126458200121478) (lf 139654083887216) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638257865) (lf 107761266884616) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 3195253) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 109961766567966) (lf 26941189365777) (lf 26941189365777)) (node (lf 132506252353681) (lf 1130511268139532302) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363565) (lf 140747018862606) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516339658901) (lf 6715425569931664982032) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 100067235512366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008923978503880856) (lf 15570526312) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17248985321) (lf 135250937036836) (lf 17248985321) (lf 17248985321))) (node (node (lf 253979) (lf 98966247473176) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 131953610063926) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 1130531062167699512) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 1107986671322202160) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 80273610948740) (lf 3490077) (lf 1153052355081388080) (lf 80273610948740)) (node (lf 86441664369572064459407374) (lf 112160387203096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 7896161332227578953792) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 1153059506470518852) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490135177) (lf 3342663) (lf 13490135177) (lf 13490135177)) (node (lf 11745452171) (lf 1277980) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 1071941932593037320) (lf 15638012101) (lf 15638012101)) (node (lf 132507057873101) (lf 936857583271591944) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1187857) (lf 5829855753602429288464) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 6715425585324827770924) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879364) (lf 891797948303196180) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056519836713138) (lf 936849887495389204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447000599) (lf 112159850332176) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 139649654702126) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 1130533259848810532) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 135252279214136) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221568645) (lf 3260711) (lf 1098992671441977412) (lf 13221568645)) (node (lf 10773348927599370608644) (lf 7084261378811794538524) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 140750441922748) (lf 131955086458956) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274535) (lf 138004682899566) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3318163) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 7822194193255813709854) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 828747552983023628) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324271) (lf 107761535320076) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 114358941237384) (lf 7084252365015470014480) (lf 114358941237384) (lf 114358941237384)) (node (lf 103916265447589) (lf 7896071249239915102252) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672278) (lf 1130504671606538262) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975162455) (lf 108861718052886) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118208171532423) (lf 7526974227183351070744) (lf 118208171532423) (lf 118208171532423)) (node (lf 94905178124558540946620442) (lf 7822320306140008218676) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 1071947981182058534) (lf 1826911) (lf 1826911)) (node (lf 141304358904001) (lf 140750776959046) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4764917767) (lf 3309873) (lf 9445804931310846591046) (lf 4764917767)) (node (lf 1324114369164140550) (lf 7084333436405832597532) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1026932878649892996) (lf 1966192) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15503777959) (lf 1153059509289091182) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479126669) (lf 3309929) (lf 112710479126669) (lf 112710479126669)) (node (lf 91277957943850287122169870) (lf 9371756724247253647390) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 698139315632504846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946281) (lf 9445561705045130936332) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190542357) (lf 8855211853688846254096) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 116559775957036) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843415) (lf 393243) (lf 1843415) (lf 1843415)) (node (lf 140204310421719) (lf 936857584211116054) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1261038683667218440) (lf 7084324427007554584600) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9224227824150015983770) (lf 7379562420672666271798) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818524) (lf 138004547862576) (lf 193520556818524) (lf 193520556818524)) (node (lf 3514795) (lf 135256305746036) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9739988966106397196292) (lf 3375425) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 7896026204447548293148) (lf 12416491657) (lf 12416491657)) (node (lf 57729259986953) (lf 698139315229851656) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908965) (lf 129751499767816) (lf 1908965) (lf 1908965))) (node (node (lf 25840603750411) (lf 3211639) (lf 25840603750411) (lf 25840603750411)) (node (lf 62125695688721) (lf 112160789856286) (lf 62125695688721) (lf 62125695688721)) (node (lf 1080987069898653840) (lf 138002669092878) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507057856721) (lf 82473304375316) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516339626117) (lf 7822230214356251344912) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 9371765740242601426990) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 15973179502) (lf 761883) (lf 761883)) (node (lf 2007225) (lf 130853024677926) (lf 2007225) (lf 2007225))) (node (node (lf 1302683) (lf 9371756720948718764056) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 8855392018564662329398) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1098979474550980664) (lf 1892581) (lf 1892581)) (node (lf 3326223) (lf 1062957271447273520) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 2483101701) (lf 3440927) (lf 9445615772429915291704) (lf 2483101701)) (node (lf 999886538786652302) (lf 139648178307096) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 8855401031261475225664) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 1130531063107223622) (lf 15638241445) (lf 15638241445))) (node (node (lf 80396297311661228071944203) (lf 3342667) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 26941055131661) (lf 8855392004271011168284) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399305) (lf 1130481581190922252) (lf 14027399305) (lf 14027399305)) (node (lf 132507057823917) (lf 1107999866670202888) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175837705) (lf 7379382255796850196496) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482805) (lf 7822230229749414133804) (lf 1482805) (lf 1482805)) (node (lf 16443416787) (lf 1044920335634071572) (lf 16443416787) (lf 16443416787)) (node (lf 1675403390463148084) (lf 936857584076898324) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 84023517546404981246148614) (lf 1179664) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 131953073193006) (lf 12416622745) (lf 12416622745)) (node (lf 6510321741) (lf 91269867372582) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106302) (lf 127556503011396) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 9445777908613570691140) (lf 11074183301)) (node (lf 12148056197) (lf 86871887822876) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 9371900864724097204300) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 138005219770486) (lf 7986798663) (lf 7986798663))) (node (node (lf 80999653353768227677749252) (lf 3473761) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 6641611579735509680158) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 891797947766325260) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090799) (lf 129751768203276) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 82814444134824463330082835) (lf 85771570872336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702859460773) (lf 7527172396562072010796) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038151) (lf 1130512368188047382) (lf 14967038151) (lf 14967038151)) (node (lf 13798732086116386258998) (lf 130851950936086) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7895918115861830975622) (lf 85772107743256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548443) (lf 123157382692916) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 1130538757541249062) (lf 8523604055) (lf 8523604055)) (node (lf 1157564758318907584) (lf 16376266868) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 1153049061915361384) (lf 11208302727)) (node (lf 12282290311) (lf 9371729701549977747484) (lf 12282290311) (lf 12282290311)) (node (lf 1468229558448218118) (lf 9371909876321398472788) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1621357445551800420) (lf 78074452492296) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 112711552835717) (lf 3309933) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384938639) (lf 7822239229252087496734) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 16845488142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913457) (lf 91268994875406) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 7084333429808762830864) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 9372026947921477763116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843413) (lf 12349300792) (lf 1843413) (lf 1843413)) (node (lf 9372058511608756486326) (lf 1107999867609726998) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10268893333) (lf 8855211858086892765208) (lf 10268893333) (lf 10268893333)) (node (lf 4362575901) (lf 105565330604086) (lf 4362575901) (lf 4362575901)) (node (lf 193522637217884) (lf 138005219033136) (lf 193522637217884) (lf 193522637217884)) (node (lf 3227913) (lf 8707691955289546227748) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205143287027277830) (lf 3506497) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166211170440) (lf 7822284264148849655836) (lf 101166211170440) (lf 101166211170440)) (node (lf 13490512069) (lf 10402988040) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 140746616209416) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 3342711) (lf 96216999387275) (lf 96216999387275)) (node (lf 62126769446929) (lf 1294366) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839167571) (lf 698140415546802196) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 9932505108) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6641530511650192507012) (lf 7379517363785671557136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 8855301942174068244526) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 16846340214) (lf 1810643) (lf 1810643)) (node (lf 1908921) (lf 13288128560) (lf 1908921) (lf 1908921))) (node (node (lf 10478164998020038606868) (lf 100065759117336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 131953610063926) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 891820488761327684) (lf 1990887) (lf 1990887)) (node (lf 3358995) (lf 1071965570347876400) (lf 3358995) (lf 3358995)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3375385) (lf 140751448047664) (lf 1161938600137375748)) (node (lf 990878240020267148) (lf 8855301930079440338968) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341871) (lf 7822338327135587500096) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 1130533261996294212) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490004103) (lf 3227973) (lf 13490004103) (lf 13490004103)) (node (lf 127555698196616) (lf 7822320292945868685340) (lf 127555698196616) (lf 127555698196616)) (node (lf 114912455614601) (lf 828747552714588168) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 1071931485487235080) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691421747) (lf 9371909846634584522782) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130493676355878932) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 127553281785876) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957885309060) (lf 105562780467216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107974297) (lf 109962840309806) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 137999715532836) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 16509747248) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 1107999869891428408) (lf 2483200005)) (node (lf 29140078338053) (lf 131951596797976) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806492703664705601592) (lf 9372026958916594040896) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547813) (lf 1130537660177088582) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3473749) (lf 13624500363) (lf 13624500363)) (node (lf 90673421238059478307651620) (lf 9371909845535072895004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996939) (lf 10403020812) (lf 5167996939) (lf 5167996939)) (node (lf 8855504637150434525356) (lf 9445795890026731372552) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114908697059469) (lf 83572547584016) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325524299797) (lf 7822239236948668891180) (lf 64325524299797) (lf 64325524299797)) (node (lf 14295802005) (lf 10403102742) (lf 14295802005) (lf 14295802005)) (node (lf 16443547861) (lf 1098992668220751892) (lf 16443547861) (lf 16443547861))) (node (node (lf 118208171548823) (lf 9372026932528314974224) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526425) (lf 100067638165556) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 891803996086911014) (lf 15101305045) (lf 15101305045)) (node (lf 70927023743073) (lf 140750642741316) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 1071971073811923014) (lf 1543577607)) (node (lf 125905692565637) (lf 7084324429206577840156) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940561512800755716) (lf 131955623329876) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638257863) (lf 1130538761970434152) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 3195235) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060943) (lf 95668115193886) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 1062934733606715404) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 936838891842076684) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 9371657637358869921808) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 112161729380396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164759) (lf 1130534358420930582) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880247) (lf 828744798566744086) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 7084261376612771282968) (lf 1253401) (lf 1253401)) (node (lf 2056383) (lf 116560312827956) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 138001863180336) (lf 15101321375) (lf 15101321375)) (node (lf 3227907) (lf 134155988795496) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 9445804950002544263272) (lf 11208417415)) (node (lf 1035927981531652230) (lf 98966515908636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117661167575174) (lf 139652339056726) (lf 117661167575174) (lf 117661167575174)) (node (lf 16175145191) (lf 90169080578056) (lf 16175145191) (lf 16175145191))) (node (node (lf 7527046286980976582794) (lf 3375473) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071961176664227982) (lf 7896071241543333707806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132505178579089) (lf 828747553117241358) (lf 132505178579089) (lf 132505178579089)) (node (lf 70926084153393) (lf 127552879132686) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 117108525670547) (lf 8855220860888101011472) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 9371756733043346669614) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101141145) (lf 16845946950) (lf 15101141145) (lf 15101141145)) (node (lf 17249001657) (lf 108862657576996) (lf 17249001657) (lf 17249001657))) (node (node (lf 828746454143238280) (lf 6715425574329711493144) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 112162400469046) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942032) (lf 1130512370469748792) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490059) (lf 8781713119864653971494) (lf 3490059) (lf 3490059))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 1153049056546455600) (lf 1138823)) (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 131954281152576) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 1130537660042870852) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490004101) (lf 3211591) (lf 13490004101) (lf 13490004101)) (node (lf 11745468587) (lf 116558702215196) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 1130512367248523272) (lf 14027399365) (lf 14027399365)) (node (lf 62129722466349) (lf 936856483759947784) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908618) (lf 3506559) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12282405043) (lf 7822203208151649861676) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158341) (lf 1130504671472320532) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 140747421515796) (lf 16577880275) (lf 16577880275))) (node (node (lf 17044108140551) (lf 109960827043856) (lf 17044108140551) (lf 17044108140551)) (node (lf 12953526455) (lf 117659421818926) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 1130512369127571492) (lf 2056403) (lf 2056403)) (node (lf 115457138711704186634747998) (lf 13960151096) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 1044949475913433156) (lf 9463472261)) (node (lf 1315106070263595045) (lf 6420178592157042720796) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 106115624304824) (lf 139651399532616) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 127557308735592) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932939) (lf 3539287) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739076749) (lf 6641602572536254922782) (lf 130303739076749) (lf 130303739076749)) (node (lf 128656552321162) (lf 747682759690207244) (lf 128656552321162) (lf 128656552321162)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999))) (node (node (lf 936828446616682632) (lf 6420169578360718196752) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973740197) (lf 7379562415175108132908) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1130494776001740822) (lf 1761367) (lf 1761367)) (node (lf 1103514964915290292) (lf 10066722838) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532435) (lf 6715317487938654404632) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 7822284277342989189172) (lf 499755) (lf 499755)) (node (lf 14832803997) (lf 1044926383417786406) (lf 14832803997) (lf 14832803997)) (node (lf 17249067249) (lf 130855172161606) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 2617368583) (lf 3178801) (lf 8707908146763358076998) (lf 2617368583)) (node (lf 1324087980348203014) (lf 8855211860285916020764) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 117111747289221) (lf 1753174) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 1108016360619688046) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 3211625) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 98966650126366) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 1098963530625744908) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144046262788341934) (lf 7305739392490930634764) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 29139004465171) (lf 7379472327789397770256) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772796967) (lf 1409068) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430150857) (lf 16845668388) (lf 14430150857) (lf 14430150857)) (node (lf 16577781975) (lf 1107967979624464406) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 86871619387416) (lf 31337759285257) (lf 31337759285257)) (node (lf 1400987) (lf 131953475846196) (lf 1400987) (lf 1400987)) (node (lf 1144037465621446814) (lf 16846028848) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3391749) (lf 140753327095916) (lf 3391749) (lf 3391749)))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 12416508041) (lf 98966515908636) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 107762542403652) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 108860778528776) (lf 16175145189) (lf 16175145189))) (node (node (lf 17043571204107) (lf 3277173) (lf 17043571204107) (lf 17043571204107)) (node (lf 62125695688749) (lf 112160789856286) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069898653896) (lf 891797947900542990) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107217) (lf 114358739140622) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525703317) (lf 7084360451406527102992) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 7822239238048180518958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 16846225512) (lf 778333) (lf 778333)) (node (lf 2105589) (lf 140748495257636) (lf 2105589) (lf 2105589))) (node (node (lf 221203) (lf 7896017195049270280216) (lf 221203) (lf 221203)) (node (lf 12685058205) (lf 1490998) (lf 12685058205) (lf 12685058205)) (node (lf 942183) (lf 1130533261190987832) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 891820483057057840) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1089541) (lf 3522845) (lf 7305793459875714990136) (lf 1089541)) (node (lf 105014031999119) (lf 9371864807339775852568) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325175) (lf 8855392024062220468288) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 114362498113606) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379382255801213173892) (lf 3457353) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772016811) (lf 139648446742556) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 1098963530357309448) (lf 13490495625) (lf 13490495625)) (node (lf 132507057873069) (lf 9445624753240890982408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9346855575561) (lf 6346364587667236257808) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 7084360466799689891884) (lf 16308953267) (lf 16308953267)) (node (lf 12544200348022960848916) (lf 1130512368053829652) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007157) (lf 7305793440084505690132) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327059) (lf 116557896908816) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526453) (lf 7896161322331974303790) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 1071946881670430756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358953199) (lf 140749837434936) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 1107999870696734788) (lf 10000375941)) (node (lf 12148121765) (lf 86871887822876) (lf 12148121765) (lf 12148121765)) (node (lf 140750441922744) (lf 1671244) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986864231) (lf 134154378502260) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957888517) (lf 3375457) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763674252) (lf 8855211861385427648542) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124504285601153036) (lf 1130504670935449612) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826438291503) (lf 108861046964236) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 114358941221000) (lf 85771570872336) (lf 114358941221000) (lf 114358941221000)) (node (lf 101716973625493) (lf 8855301941074556616748) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134471) (lf 882790749182656534) (lf 14430134471) (lf 14430134471)) (node (lf 69826975031351) (lf 13959872534) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782210711) (lf 85772107743256) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 7822338320538517733428) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 1130534359494672422) (lf 6510338135) (lf 6510338135)) (node (lf 17248952545) (lf 15570960488) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4765048839) (lf 3277107) (lf 1062977069367787624) (lf 4765048839)) (node (lf 12282355879) (lf 7379481341585722294300) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276696404100) (lf 139654083887216) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9076870068535266164902) (lf 1130538762775740532) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 3342697) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122137102) (lf 7084369466302363254814) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707800064226900869260) (lf 698140415144149006) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 70926084202605) (lf 1062963870664851468) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 46732801155093) (lf 94567664025616) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633258007) (lf 9371900847131911159852) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101255833) (lf 1269808) (lf 15101255833) (lf 15101255833)) (node (lf 140204310421687) (lf 1044949472826425366) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1261038683667202056) (lf 7527046284777389129752) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548349) (lf 7527136373262611120182) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922204) (lf 130852286480432) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3547567) (lf 140753863966836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637880997) (lf 100066027552796) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 1130484879457419272) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 130851011411976) (lf 16175145161) (lf 16175145161))) (node (node (lf 81604190059559036492267526) (lf 3252619) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416605713) (lf 116558836432926) (lf 35737416605713) (lf 35737416605713)) (node (lf 1080987069898621072) (lf 1044920335231418382) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419347153) (lf 936831195797438484) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 117108525670533) (lf 8855247882485865283600) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 105564793733166) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 16846274670) (lf 778315) (lf 778315)) (node (lf 2105577) (lf 135251071254566) (lf 2105577) (lf 2105577))) (node (node (lf 1269907) (lf 7084369463003828371480) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 116560447045686) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 1130537659237564472) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 1071964470836232240) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 4630585349) (lf 3490079) (lf 936857586492817464) (lf 4630585349)) (node (lf 999903581552459926) (lf 8265096191712208519192) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1130533262130511942) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 116558702215196) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 698139315498287116) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057627309) (lf 1153035862943989768) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1224988445433233416) (lf 7526956208386795044880) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638579221) (lf 8855247897879028072492) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916693) (lf 1130531059751780372) (lf 14295916693) (lf 14295916693)) (node (lf 13724904574675183108148) (lf 8707754996888236507156) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87421443301523) (lf 139647641436176) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515701) (lf 139649654702126) (lf 1515701) (lf 1515701)) (node (lf 6510321693) (lf 137999849750566) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099733975230) (lf 129755526299716) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 8781713136357328388164) (lf 13221666949)) (node (lf 15369412773) (lf 9371657643955939688476) (lf 15369412773) (lf 15369412773)) (node (lf 46734143692805) (lf 117661435084876) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986798631) (lf 1071984265065775208) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 6715398556030482104350) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 1130512367516958732) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 130851279847436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 9371648630159615164432) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 8855337969871575646252) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038103) (lf 114359612391446) (lf 14967038103) (lf 14967038103)) (node (lf 13798700558169410289718) (lf 134150485868566) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026205551489900690) (lf 9371648634557661675544) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056381) (lf 131953475846196) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1153012774474874918) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 16510484598) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 1071986467645800556) (lf 13355786375)) (node (lf 15503646887) (lf 6715425576528734748700) (lf 15503646887) (lf 15503646887)) (node (lf 12027736550504451858438) (lf 131955623329876) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13282160193960349040712) (lf 81372987424776) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552966797) (lf 3211631) (lf 112711552966797) (lf 112711552966797)) (node (lf 855780147877691534) (lf 100066161770526) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132505178579145) (lf 738675560569667598) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202545) (lf 9529851918) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 86321931657363) (lf 7379481334988652527632) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957911) (lf 139649520484396) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101239449) (lf 16845832248) (lf 15101239449) (lf 15101239449)) (node (lf 17249001717) (lf 8781695096670051434518) (lf 17249001717) (lf 17249001717))) (node (node (lf 10268893321) (lf 94568200896536) (lf 10268893321) (lf 10268893321)) (node (lf 4094074925) (lf 9371810780636921724982) (lf 4094074925) (lf 4094074925)) (node (lf 15101321425) (lf 140754333728816) (lf 15101321425) (lf 15101321425)) (node (lf 3260681) (lf 8781713118765142343716) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205143287027277828) (lf 3522881) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 127555698213028) (lf 7896071240443822080028) (lf 127555698213028) (lf 127555698213028)) (node (lf 128106595147973) (lf 16845438984) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960523) (lf 882780298319101960) (lf 7449960523) (lf 7449960523))) (node (node (lf 87420906365063) (lf 3449251) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124826914795126800) (lf 139648580960286) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430150867) (lf 1130485979774369812) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837136) (lf 101165002326036) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7822122132367603810436) (lf 100065222246416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405154423445291032) (lf 105564793733166) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810635) (lf 17181139072) (lf 1810635) (lf 1810635)) (node (lf 1153056760913526968) (lf 1703984) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10478164998020038606860) (lf 9371765728147973521432) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 139650191573046) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1130512371275055172) (lf 1990891) (lf 1990891)) (node (lf 3391763) (lf 1153030364848504880) (lf 3391763) (lf 3391763)))))))
set_option maxRecDepth 524288 in
private def p35440 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47861618252a3bf224c8e88252a3bb00dc89751db883a47662e6821ea35b235433048d791ae20e2432c351064a21948d651d7801218942928456a3ab149c0bf51d3910a223a8e8c8b5106d473e2c384d2a39b181433051cb8fc621cc44a845c8a7f192c3ae85ff0da114ee29f853b0b2d47261628252a38f01ac87151c58e12189430051c38c4a14948a351c186b246b246bc87311ae1972763c01d00323b1a8dfc63d0a66117a8ded1a1009623548ddc07b0fc322d43f051b98ca20dc602f846a86df0dbc1e08370a36f00bc0929184a36b20cc3f9c8f70fe546ce2a1846aa363003400481baa35f00240de51ad8c6a014c12a480391c2200a8d5c06508d146a63a5874d037d0d2e11e817b068f0d2c1dc8346a34f150423251179766070e1ec83db164106fe0e18011037d39e63a691169ccf397c73c83291ccd46961fd85bb18d11ab600980c9212d1aa635685f70d51210e4758842a347081c09f9096908b220442251a18c6619828cfc28b05a94676314824aa337027c0705199882a1064133519788260da28cac13f0379464e43988d6a32345dc330518f80460a94118518d827e060a8c5c1790689462604f810ca30f027c0845185813e03928c1c7110635460680190050daa4002852c1f5214a165a8bdc16722f545fe3298266a2fb103486d490d874a10da47fc35d121a217e47f885ea2f716bc216517985660aec14880e2a2ef233489f845c841707cc1055175874a10ba8b9c09f01c545c60fc81f301c545be280871491db240c476516d813e042a8b5c7970d9145a61488014a297012c8a5516786a609528b2c40d085d458e320845c91df015c22f4829905223844775161861e0f528afc3bd079e0ac28aec64f0c01456e12a91598d9a1f628abc1470a76142a8aac0590265454e03c8825904a240c3ed515191a2214e47b8852a29f197c8a6c2530d9a2332427c901109d452e22e8079111b223448087d8a2930a3c16f48a591fe22928a3c497228b00d422b514387f210928a0c823227f2404446513d80b6025a89dc2df0d9544d63c39134a2731fb441351378d960a3c1ea51358e16165a899c3210c16009c119486586fe20bc4808864a2633ae408c8ee4a25f04fc0bf40eb8b9a10743d040e781ce002c0755093882a424a896c7850b921d6c3cf512b83da10040c8821098d719dc26f870298d317642148c23917e230443e421f83ea087a3e8c59b0ba510e629a87d11039061e6118c690f5231aa0c0c181001a061a21bc439076e10da894c03f08a51f163ed87c3800e1f143e151278d0a12ba86cc06921b144963c287430f3e161438a51238bb21e4c890d07f116d202647f8808a1b3152486c511f88361e8a88ec61b08a1446e36e862f0cc544663058230a22f105c3ce51158a8211aa889c31707a944462d684d8a21f191c235510d861e0daa885c03f0305442609f81c08f471e143d1486791c2219a883c11d008e44248838f2ea21304740258f7ca20f441c024804321ee3dca883c11d1efe1954021848308d144160208014899b18842668450a20711fc8795101a1fa198287fccfb19f2165a87ed0f9119d43ee314804108a9222645a8888a1f3240c41250f78a86120c23350f5890a43ce3238468a1e3150c241846aa1df05041ea50ed827e20b601e833f03051f363e6882c815307e405450eba182112286fc65505c11c363d38b5a86670ccc313870d0e5d208611c80148faf20842ec87d71185206686f8818a1d31abc17250e78d021b22872c78504ce193c32987a2a1c7195423450e187e2082286fc909116d43760bb81670029436e14782e4841316bc10450d98ca211b286bc65508d9432e0f990caa1ab195413350d387d610d2868c4ff0a59221e44387ed91ee1fb2864c1f32191236e47b88daa19f16a426a488592062212866c0010c1a1a4c22388db11ee221a454c909115122b63fc88b89083241442048ab918222b23e8c7d11155432e2d890c987d6082a863c889116a20aa838c5b120e1431614790a68f3b1e143ce50c38002182422386612183221448188cea17f07d40fc810a91cf239c37450bd851e0b8285dc28f0d4208ec15949078bfa17fc36448e98bea17dc36448e7920e242447347d38fa623a285cc3e9085d42de1d1842ea16b0e6483c50b3875a0d72858c0db041542be14782b6a15b20bc4808882a15712b42cb50a980c2042a84ac3f72129203e43b87f9920a203a3eac87d02421f543fc50a7846e0fb41584221820e0882852c147043d0cb6196887710b3241442c50a389fa14d2850c30f2139427e1ee8a88a13b0a3c1f683d4a137052c0e9509987de05b421650978416081c1f78182a12b0c1c1ae509383ea069410f50918c4a115a367c8230d9b240441741118d9a17ec367410f821e003c08848c59222109443fc7d710fd1f063e088c50be5212e475884a908f2424423508f827e0052846c0dd056d422e0fa8220a11308f4141508783da0bf41fd84290426421643a908392122062840c90f103f230440f507f9212241a83ec42f07720daa83dc39720f30f9c217507787da0aca83ac42920e7241c4848874a0e307cc06f83f1041508260f9816f041110b60f98208885710b41d5842aa0df07ac2cf83dd03f917760f685bb07f608422edc4ab09a515be2ee856f0bb541b61bd83f7085541ae34583cf0b2d) (ReplayFast.packedGroup 6 0x4b0e34f86fca5830b7495fc64f04cd4af609f82bb2329148e20a836c8a3f148c28f52bb871a10ba95cc40b08614ade2eb883d1171224602891f5058e224295ac30f06814ace18b916ea5630a5c300465b919e196a957c2c70d714ab62fd86a2a557430432d52a9881e10d2443c60d0132009415180bf110e111a953c41707a94a96483875ca5471fe483752a18776082a94fc6070cb548fe029923ea53b44fc8b1529b883a4a662e6908aa52f182433052958b52134a949c8cd2341471634091c4a5230d340e0528f82d20522946c6070cc14a2e3088448a513065422f52878a4e115a942c60911814a0e1db83728fe71fcc07c5281806a186c22a527f8b0e179a480c2c3120149f61f5842ca4f7103c10d51d186a2474293cc311029149de5c7819b16d949d618a8148a4e716c410347f38fe61f1a8e9d1d308bd19962c684d48cc719942f48662a4e3171c10e526f8276008404c87c28a5714ac848526d80be119a935c05f221d49462e68222a47712b40544d8f9b1a363c2cb523787920dca875d20d0c1200a48755235809e48d2913c63504a54836304865ea3fb193423551f9919a19728e8d16323a247928efc29d063e1f9a47cc05111f146f63038664a36b188422a51a38cea1da43b9914f8e2a1802858c7b9086d425e0608014a12b1054835c5c7211524263dd8436920b16ac1f7820a920716ac103490181f246d412948f9a2c6190416191de91ef195423548eb88ea46f2470c1f3234523260f99096918318d48a748bf8c0a489a45ac635246d22ce31c923a91631e24835489f80ce494244ec0452469226e36c91fc913301248f0489780ae47e2449c057241907f60f581fc842707b410948818b6242c20ffc1eb03fd08060f5820083f707ac0fd487386ee425210ac1ed042908460f682108443106411047958f061e523c8c7830f211e3e3c1878e8f271e0c3c948639102218a40bc881102d1fee44087fa8f9323043e44871918222fa405c8c110151fd643987f48fc721cc3f147ff916a1ffa3e5c8b50f9521be45a88928fdf22d43f7486d91d6227a435c8eb112d1fde47587f6907b241441e47e7920a1f9a3e7c9050f9d00b6482802c8af324242bc413d921204f204ec9090139216e484885a87cb23841f2430d91c20c3242bc8e111f120ee47b883a8fcb240c3f247eb92061faa3dfc9010f7d17ce46485f28af322c42bc483d916615e2254c89d095120ee44c84a88fff226c25443e590e20f921dac86f07691ff643683b48fcf21ac1da430d90ae0c32146c83d05191f9641d828c827b1ff409e47cf8ffe04f204ec7e501391f263f3809c805b1f3c01640078f92001a3e3c7c7000d1efe3df80068f971f2c003520383e6480a8fac05123e9479602b91e4a2df1e1c8b7518f8c1e463a8b1c05722c542e620690b8a1ef01a487b50f180d243c20a4c1f702911c563c387148f371e143cd479f8f0a1e7a3d0c7850f4108160f98204840f07cc103420d83e60832345c7890d1508760fa821c844707d4111421b83ea086a896c417225903ae3c280eaa1ab01ac86a5269898e1152933c3c907860daa932c19f00290aee07d8014856b0ad41dd82baa4c7120423452618daa196a92fc7c3119d497604c80f8a4b7004c070525980be495e3268468a373122c2a091b8a4ab474c22e51158c424452850c4132141205640a83b5118221ba928c13f24a1494e18e8182907321cc41c525186ce0702927c4ad09b1453688d82c522992016383853306b220128a7c2c50dba453a926c1c10026043288fc5c9223d448e052810c91f716e48914805833a1cfc47d8804a497002c08651918c1218cc8c846ad8b621ab28d3c651234d492628a88b9114724144515247901e108a922d1350b2e490e0a3850aa1af01ac86b52418286165a91fc63523fd48f6319845ca47747d416791dea473045c03c52378dce198a91ac63523c148ce0508596a463182431786dd0cbd48be08e8078a45b181c8d0516b8d0245aa915c6810d45464e3f191930cbd48a68c987e2a44f1b8c32f5225a2b201d2465c8390be621cc465448980d2122228fc51f0b2d488e323922180be11a246cc90311b1487e30885130e3d1fc648087f0a3fb0a8c30684b523f9487641782fea437004c08952198d7220e443988e4a3c7186c8f148f190721c7c43988f0a42f0a8c25a80bea3c7149c8f14869921221a41da52158cea1802909c6870d95484630b86810dd61a9a907c5ff0d9548361a891e4a41707840188096a413191c2468468a40f1d4c1b7520588ba224607c87f31121480e2d78206909f17dc365430184a60c04417c84f105d48061dd82de9003240440051ff86a2095288ac03b222923ce44988f30e7d47f633e8692a36704ec0ce44898c8e12248d9435f86be0f528fdc2bd021947e61ac91bf23ca47468e88892a3ef185c01d847f222b134422a44cf899e12fc2cb46458c8a122488a51f58c7211728f9c6c923e31d0c30051678dd6442247dc87311f9231e48188c70be523ce45a88fa8c7f2404479407f8c7e459a03ec6810d4d000603e800100fd47be00f8448a2131a0436541db83b644228f6c6eb0c861b2a8f5c29b0d4d1d063fc881a8e7b0a5c1ea45ef8e8217bc39e51e98c7e0d6412a51e78c8e122423451e3807e478a8f2c64104a9478e24a8456a2b707341a8915b00f9)) (q (ReplayFast.packedGroup 6 0x1954878854106d9222615181f3096a183444d8b0d14922c6446e82c51112111c225815d1a1231d413684771a39364e36c867d006607e40fb9105197231c43068d93195e09b4662862f2805364e162863b009248641294cc79b2650246634d93853e0a8c6c95423a8460b1c1618db4a84716542c585830b22338416290fea84307e40fa8112a83f07e40fa8113217e0af408a92dea83b456403c541b87f6109aa0cccc1096a3802a0bc5ed0cb9505609490bea8271db43cf541182520422a07c04b0c6618248d680788cb7196c88c540da1f2233c32e540b83ee07e400a5409854232aaa03c1f903ee18bca018014a80b045485f540383f207dc8828cb9002e00cc01e8c71193e11dc32f88d50fc250040e78269196950060fc81f500024cd408a810b19354ffe12c825b08d94ff605d81fea7f7095c1c882848d371a5434d8600a7f3096c32b487990be21e29fbc7890d0a165a9fac59f26bd4fce0d781b5002920f62dc878303d6167c41e53f1852a0b929f7c4150b9606dc10f53ed8b3e40ba9f5c415034a086a9f4c5cb034e08729f3c5cb034e087a9f2c4150366086a9f1c59f205e4f8645685d88ff715bc09087fb11854f7e06d820ca0871f5c109502f87c602c40ff4e99a05e3a64239904280fb1bbc03e53dd84ae0b8a9edc683095d146627e8518a74702449d1537b87760edc12c937aa7b3024409b53d784b209f29eac41b05cf1d2c2e4879e85c70b9c1e182e2a7a705bc90153bb87de4eea9e8c25706dd1e8636187a083571d6c0d553cf84ae4f3693382e0a797187412553c98b8a1ec43d0c41b0f414f1e2d59098a78b035410353c38f720e8a9e0c40d216d4eae1d393aaa77f1acc9de41ab83560db29dec4090b821e4a9ddc16d040942d620690b4a7731c3c285536b85de4daa9dbc3e7086543a607690e8a76b10349d9c39b08654ec61d6835aa75f1d343cf484d903e21329d6c7b926c54eae1f58432a753035486553a78f5e4e963618e78a7470ea433c82868b87170c2f353a1831214d29cfc263232d4e7634e86970c014e6e1fe8790a577102c95d53578f724d5a9ccc8ab0a694e4e0679392a72f08dc1a053958d661e4a9c9c0c300294e4611b827ca71f0c3c1a2538d8b0e13629c5c4d52713188422b53878e6206241b7538584ba0da29c1c85f10394e062d5842ca6ff1b0c20d82e100c60b929bcc3f126f14df62818148a6f7040416f53798b564d1a9bbc23706854dd61f49354a6e7034c102537189da31529b7c17306894db60318014a6d71acc473533f8bf24cfa21ac7b9086942c61d290b0a6d31a7c06b82b6a6cf1e9448648e791ce1e4a952c64b25494d96205838f085d4d8e205838f08654d3620c934ca6c31944232535f82a607f29aec34926b70f24159535982f210b29abc39b086d4d562068434a6a7103417253518e6e1e429a7c3df0b4202ec100c15d04014d36081906a87470e8c21b47bb8f7624329a5c10305c922ae455890ea69312bc2cb486d90da12da9a3c0d304154d16158934385261a8a9a0c03f23694cfe2ff86a2a0f3102c1c19078842b102410a8791267b0624398836ca677095c16f53398b56082a99bc06908cd49ae30a92d8891b12349355335808a046c03a5333839e4b5c4128000a58f04fc0ee8037258d423e030908ea6631904129532fa5b204748a9414182820c6a996c063258120b6294882ca437018490d81c4a20f007408e91532625212e2e5821e8ffb01ec883800085ab0b5442587fca65704548a553298b8a1e7a993c06524ad4a2e289928aa64b18a42479268a64718d43305321806e425c0c2483f8132093c166c0f7032e1f0a164c60b003a18d402287db0fb243e43669119046622749138255060e0f7c16482cd10d220fc154520f8bfa483a116c32104594bee31492faa63f150c236531d8c260ca403a88250465217630a885ca637172c8455319826a039a1c0c42107014c5e433837ea50f00ec229447d88fa4a1a98ac11b229523ae303801b039e23aa989c60b25b14c460509126a61f4b34000530d80f24b363f092cca61718cc23a801d2613182c97c46878032452a14cc68705314c1e00f807aa60b1b4c33153038b2e050c285530188ea468297fc60b0c5e1b7432d92d8a47300640229238a5fb150c23e88f6a5f7010422b52f9a32601e297bd0c1088d4bd629e85370b2d46b63f091aca5e71f8446a911aa5e311ec93452ef8a4e44a2976c61b092249a2295c03f0a5549a601d9268a39318ec8e452eb80d6440a974c63b11314b9619192e4a5cf1854223488d8c8e2232970c63b0032045c97052e58c2608ca345c4ab0d154b8e187836ca5c30b3c96fc07922b2094a446c485235501de02291f5111a01da96ec1df22794aae95584469203013c480412580b2049404f91faa5b7016409281df012d4b66011829f04614b5e0148321046547fe02991fea5ab150c93649018132046448052cf805611c49678232a5a70c3c209836ca2a30bfc8a88662a5a30fb4857465ba1f2196a967d0f9119e4682931c65524c54b3646a8662a597222c3e682328603013c161863506014b260c587bea20344cc3059100a413017c90452c78a52060a962c16d24a70fbc2d8842c90bb00ac22482330a1a494a26ec85d06b9135e26b857f09b94a4636691fb23ca004c94851fb8c82015c36691fb04a5) (q (ReplayFast.packedGroup 6 0xd242968704817b1834371911921f2233c660849d24ae32f423886330cbd00160028ca6815f1904a0f40058c32502c00b83bd079e0adc08e8005015e13ac02580bd029a33dca1082bd05ba36bc3208253283e20c423990f91c0a463c0208d90829b012c371860508ea18cc97c40bd809604741518017013221443e08e05008200fc6c88d1d231e208c413882b0f7e1fb43f080bd029a01d23e0c11d08e61f02428c6e30c0a11d43199193247113ae00b8855023a0a8c70d86e3110e1f6c418885105fe0af4275803f1a2a50846779235266a369c0e481cf0c9e099c69d895186c63792275c5950b06136c6fe84b508ee25445a284eb1679221e302859503ee162c2c1859103f2221487c918f1b1e44146fe84b508ee111a42ac11d054616542c181f903ea1934234846f08f6136c4438d23022642fc16e84eb10aa12d45a286e31ad9215670288551b45348e1518ceb19ee12d4371895109d62d12443c11d0f82381437192cd247102be002811d054601bca058017077a0f3c15b85950b06136405794191c5e01043718f692626208c413882b10a61f8417f82bd284204c467980451bea4cd2057c5950b06136408e82a300de0ef41e782b7015d21560248635283d02be09b8950800b047415186192816005c1de83cf056e16540f9858307962154112860f25b2208c41587e10ee6221c26c800500964cbc03a84731c0238dc01f83491a320ca45218b19015e05343df40058b2a160c26c860f25b220ac3f08823023a0a8c0378017077a0f3c15b800508de348c03a8df5236204c26fac01703e625444969419015e00fc3df814d1a31348e0229216800b183c96c882b0fc2209c3f6811d05464cbc91c8005017e50646798e1708fe4c9a443c8550c1e4b6441587e10c32502c00b81f903ea43d4691932f2472012c0248cef110e369a691c6f1077a1dcc30792d910561f8408e82a3002e0f3c15b8e53009611cc03a8dfb1c1a00fc691877d039e37d26fdc6f1219a1df41de822507960d0c6fd921986462c826fdc7771bf5394e1de82a3079e0adc1e287770efa38ac2188e531bc9485e67991b1a64e385a866c6e516b5394e3728b3788422cda42ac2a328160ef41e782b703ee07e442a8d93220a00f411e82770ee62d1e2c1859509b62d1c25a8de11c1a34441928b209b2701bc44dc77d04f9215630c826d10aa22260fc81f5110f0b74089485590aa186408e82a32816005c66f8f6901321bc444487db0fd602fc25a8d8b0922221a444c045002e01e44449334910f01bc258812d09e5215613682711b111f0625a88868e0b144c1948b1c8c330f3c1e2861905ca0af4a0583bd056e07e40fa870510aa005c3e086d9113631c401a80331972331c655860d05fe08c4695d0f910a1226e36c82a305fe214446c90f91136463c6958041006a3202695cc890066362a3e0c5950b06332c64a82a3006a136c70484b501162542382c3cf078a186417082e5057a502c00b87c1198e1c143078231104e214c69582ff0dc61b643728e3f0eee394a695c3cf078a501417247c1879e0f1430c82e105ca502c0fc81f50f82215608a810a8f8300f40fc81f7220a0af400b81f50f8234ac36c90cd1b260a8c17f885110aa23643f0889b00ea34440e381c9039e34dc6f0915186c646c26c9ccb908e6364a866c6d903f207dc88280790fb61f74442885305fe0a8c65c8c9f0c1a4a2c66794070ee63312695c2bd19963824151826d1c7e1b8c23b91508f8307e40fb9105000a1f0469580010fb61f7444287eb10a6433466592171c114336023804b0db2433417f82a3197232f43068655088e43c4a0c4d2b808e012c0fc81f7220a07d40e38d2b219a06f40dd921906c634540e78de4a433011c2a190cd8db219f46518d37054612d48664d2b9a42073c1348df08f83012c2378d931a561f047104d9388de1f0465e4d2b8db20a8c17f885111b2226c6fe87c18caa46aa382c0170b2a162c2c18591198e32ac6cb811d0db21c1417f885110aa23643f0889b1b1600fc682882f0ffa01d4237804b0f8120be0fb81f5038e073c0e48d891a560d8c0dd4619905e18646a648b18b76410a444c1cf039a3414695803f0912362c2398d8c8f8346ac6c747058c5a19543248d8d1b22012c302847525f119ce91480788c3318644178d75198e1b648c7882710a623740fc81f50226336a30cc889077a0f3c15b940b105e35d466385830b1616542c888b1002e32ac638860f0462208c3668619195e191602491c88c3319f436c8cab0c1e005c11890f9119e208c40083bd0796364c662864904e232d432287c10e0a180430c8673199e0d0c1918b1e8c8b18dc31c8cd30c8a32f26c9c62f0cbe11bc23b8475197232f401f92fd11ee435464f8ca30a5e0d34684c047039246ca444c889194d2c360fc81f5282122262c18595281600d426d83bd079e0adc4178d750db219f466381f903ea2224307918f104e236c429889b0d26506446e941119d52376163811905fd222601a81f903ea362c25a8b0d058e022c0848cde905f35d42c1859503f207dc88284db28160ef41e782b70db200f401981f903ee441400b823d1b260a8c4448c891a22047446e8da3058a18ec02482ff105e094a46ec1f903ee4414134826d1bc238140e7862f11ba22fc91487fc91bb0f141e5846f08ea37f470090d511ee) (ReplayFast.packedGroup 6 0x394c2c88643077a0f3c15880050c461a041e5876d229d1f7600286810dde0ef41e782b10c46190c8f947c5800a0f3c0fb83bd03f21f743e28d99191a44141588df4991b11bc92b8c8d08ee11d47094c8d991a11c46444d9999220ef41e781f903ee1f74715910505621f142378d5703ea11d49798cc11d8e3da470b829f26264c9c8fe8823105604c467985430fc2250404c80451a7e4b2499a47c58fba07dc0fc87c51b324414715cc9108ee38026ccc7c50fba355c64881f703f211dc23a92f31c0233047638e331ed2385c36e829f2626209c41588530fc20bfc1628dab25fa005469f803f18f313ac68c47c58fba11bc6ab80050f8a31e423b84751b3232ac65c8cbd003a1884262934108a2254464f8525240a326c6678045263a071c0e494089b33261432c90e2930b16542c585830b22363c4c28e2098f31f146ab8c71192a32044c2c6dd0c5e182ca0693128f8b1f742378d5703ee07e488287c518e2325464486dd0c5e11c4646895118e607e40fb8015007a31d404c91051912009430490f718f2013409d925f0cb91f160fc81f7220a11bc6ab847708ea32e46fe8019023a005401e8d1112a233ac04c804521ee34dc275813b0f8925461e783c503f207d408990df23551f766ab8c7d1ad236648d88019023a1f744c292cd12a126163ee8c7d1ad20f3c1e281f903ea120c4c284690caa0b84089812c9bf733e46908d45113a04ec0e48db5033a0d341334d23808a011c8788cd692a3047400c81f903ee44140fa8e211bfa48c430488cf11aa22143f084490ffa01e428681c70092011c6918da71a7634540dd81cf12a11f766b481f903ee36648828dfb1c2631f46ab91b1023a00640028e370fba1864715862d0c9e369c024941f00f233bc3ec86cd113938ae30486810d9645ac7148631235a006491c807919de012416e8da68fbb07e40fb91051c261824340811d0032188c30c8e2b0dce485c31686350d96369c15e82dd19de48e43ed87dd110a214c22382ff096247aa709c6191bf937ee63e8d571ad236648d8811d003207e40fb9105009601e43f088d5258246843038e0d0ede37ec70952c198fa355c6b48d992362047400c940ea36307e40fb91051aae32e496091b119954b066ab80050dba4c14a0351b1803e4b026cccd691aae31f46cc86dd236232ac665801d2583186465e9305259937d63108df4a363355c6cc86dd1ad231f48d892c10096441c6a651b18c3235d26cccd691aae31f432c80052362006408e8d992582120c871d0e305013666319804b261601e43f088d50cbe483430186071b16366424784c50a4a11428d8cd571956182c00e91b128064c1608a90bf240946c66ab86191996261431781150cbe48a4a004e4f80324b3271bcd5718fa001436991b125e64c1400c8e371c9e4b34960c6590b2a162c2c185911b1e441c97f8049008a011c7108da719de34ec960941186c60a1aa02cdfd2616362a727c01925e607dc0fc91051c9e37f4966c6332295393e00c8e170c66012c3394e37800a355c63e91b1260a4bcc36994051a9a46c40028d5718fa4c1496686d325e607dc0fc9105002a00f471b8e091a22446c00c88d50fc2393a71bc0191c6e23543f094131c9f1ff427581c7168a34fa71bd231241a18b43188e371c9d4b3636992f3259a5042a09c1f703f2005401e8d18a82300643fe923900f2071c0248047168a34b44448cd6a80b006414f9313220e209c4158045008e214c3f082ff0ffa0af40e38b452842335a982d2f30da65014a038cab003a50043f088d526095006a008079038e011ca045407a80a07dc0fc8623220a005465c8017007a327ca03940109d6071ca04cb451945501e3ed87e1110a23549459231241a333c66586310c6a1a046698caf0e124572a02c1f703f232f4a0186330096441465c801f0ce719cc90652f3823a33028d8cc7d1aae46c497992f9823a329a979c0050dde1b4c6ab85950b16160c2c892f928064bcc6c792ff1c414bce00c86d300964c2c03c92f31b2d500e6558cbd2617012c98552f9800a1bbc6ab81f703f2441497c8cb9199632f400f9231009619ca97cc1f903ee441436992f91c1238843199216a5f307e40fb91050da618bc6b092178032483446a87e100f2012c6b251b1800a1bbc6ab84832361261685f84831aae0f3c1de83c507960b94902895f2846195413388f721e215041b6826907160ac44c282eb129d481608d811d193546c60fa83cf078a07e4234865505c2044ca118b82a327015c46050cd81320464448405180a24812729c79f0d9138de2a0846c9bf71b9c3314df5898a01f2691c1f703e600f40bf4cc78d0245725a3c62110a92d160fb81f50a8606f25a1c6090c1637140208d84967b18c43304a4984860ac2443c621091e2156262845490a31d0ca0987148f83209403a40059aae00146b846198906495a275c047039201d205ec099023202fa002c3bd079e0adca058619000a31f405e80351ac2160c2ca803509b600c401982a3096a13ac68c84b50b06165426d83bd0796127492b8b3d1a2a11c468e877306921df45a344eb9ad2127492b8b3d09d61c166b284711ad913ae01a803300621dcc0f98a49077a160c1e58591069214b458c815d168502f600b8c71006a00cc0188cb9198e32ac05e8cc50ee6327c6558cb9077a160c1e58591199e)))) (q (q (ReplayFast.packedGroup 6 0x48e43ec86cd0fe248d46d380f9057a0b1c710864f22121bbc70b4c9b9c2e11bc23b92f91bf91a1e002804300fa32ac23a86330d0e18cc23a8c9b23964bfa6c8c609088d32ae0028043001201f46b88dd1198a33dc00c8df500f21f643668cab1a82019c6d78d898c822262655cd711ba233dc6628005001237d48668e3f0d0201f4021801900f21f6489f82610c4603dc0378189237e01b4722864f22ba32ac15e87430da132ae6b880091bea010c00c80790fb21fc492e426181ee0014021807d1ae232ac4c280790fb643e41308e1b1b92362488c8d8c84c301f46558d7101ee2614966800500de0a04130806700fa010c6558d7101ee261403c87d9227e1f6c87c8dd11b22331467b8d4124d64cbc86691bf1c0a184c71f8e45238a390a4c2d15f000a002489c8985280311d46fad3411c5d261670d8cbd08ee385c6fe8df513094d0623a8473110e3812974ccdf23ea365a970d1391b9237446eb862f229503de002806f00d603dc140528588f62d1a67ccdd108ee37120f1c63b2392094c1678ce481ef0f140028065079e01ac16f8069008601f40378d71050a03dc644930503c6375c6e28d9d19ca3744658847725c1078e0f192e919f233dc670928519d54ba697f87d90fc21b3446a931d113a4ba471f531d9b5e36d49188da2a60b11ec97c4c898d02193437786ca83c735c423792f912024c1464484771b4634dc0f1889d1a2220dc3f084ea99134c144808cc51a8236bc644931ca60b33dc23b8cea81ef01bc002806b050a01940348043001201f46e6930519e611bc0378d71268238ac69f8cc11b564e2400c80990586149c07b8d190fb213aa9a0ccc51a8236bc6448019263b026407b87d903c613ac68e5305808601ac90ec06900ca33cc69f8cc11b564bfc00c80990586487297fd239194d4be626290fa904320846ce52f387120e840df52c9807e34aa960c4cb22e149de16792771581497e32586caa44b0af43668252a43b03dc3ec5219858607341a8933522b2093a4b8c94b017625c290bc03b098e45c2902c3cf077a07cc0fc80e301ce00e415951f383ee07e40358014a3db18540159153a2a608c28f5c1cd0001065e024807881ef1fc4366824f01ee065c3df45678ace155c23251d58b82084a8d8c6050cbd19ce71586731c0146b66e68e33239236aa8b5d085084d453e09b810ea273374423a8dc8a1ef21dc2114ec7908621ea695c1f703e64752586d31305ff34ac17f47c1858a48748e440af896615e203ec0051aae329c08c811d19b6016463e4005815e0014047940a800b02bc0fb81f90f8200140578d6910aa35846ab80af1ad201f465384b1004a353414f926b104e1fb405e941519b52626217894c80fb35a400283bd079e02bca05803305623b1c03e88551aae0f146538d7513120b94170895104e61c1489c49898066353414f8b0d19b6046416389889d8f00140578d69281600cc6ab86171d8e1bbc87b91399ada329c6a692ff1ae943de00286170bea35a400280af10aa11a43824ec7815e502c6b4808b09e52156310803509262152382c7051ac137a66bf84211ab936262ca858b0b06164465e829f1b1d322667b82c31b5d2d8e6c182c319bd2cde34091ec9313022c4a447dd83ee07e401a80148f8b0f3c1e289888f8300cc00a40af9aae0f3c1e281f903ea1f7464892f3015e38cc3e082e11b56044c162813112c51f063ee8c911912385c0258d891aae4bcc66087c51c5e07dc0fc8ec71ed20a7c1388de90f8200540258b63007e11cc70047c19bd2346459b822d8f8208b25b1c29f00f24cbc3ed861521f238041168b629d8f1f743e2826d1c5d02be76380050d021f143ee8c891c5e1bac32186cb1922385c0258d89079e0f1487b82df015e36aa87bc0050f8a1f7471790df879e0ef465c826d05613b1e3ee8c891c2e32443e28e2f000a0f3c0fb83bd03f211cc65c8e01220a0ac271bc641229536260fb81f9195644144804cb98c2e1a0437586a4992b17a48a54c898f8a479c6b64c7380f245648e44b63807e346259bcd19039e37a2597c049244a47223eec7c50fba35b20f1c1f703e600f419b81e302f920866578db51b4e433467047dd877a0f3c3ee82b103ee07e4410498985c25082480c019003e32e23eec0051aae2cdc48092f90fba001459b89010cf6355c1e783c513120b84172826d111a32ac1388c730eee320c5b18d4d194e35fc14f8421165d320e6b084731ac931ce1de83c5085d26264c483bd078a45d24c4d421000a1bd46ab8967825a25364b38955129a0bbc4c4495585d60bcc4aa49679292259c17c895c98e318e48a54b63996a37946f08d89009618549974b378dea131435449018fba32546388d57079e0f1459b8c8305c218eca10890118e52cde6ab87dd000a1bd463881f903ee00545b18c9504e231c46ab826d19020a7c3b68b3698eb44e405f4b6396c609c41368c87192e0ef41e58c8106860a7c90c4b639912325c3088c95079e0ef41e285830796164464182e1058a5084639804f1c6e00f413b8c750a5a0d145b18c869c6f320c64092d90d9e47225b1c513064a2d8a6ccc38906892cde64383bd078a326421886df166d1f7600286810dde1f7471b8d989957007400c8caa9c6f185c3524d998f8a35b2646c46f08e6495c70d47dd8f8a35b432180050d021bbc2c583c50fba) (ReplayFast.packedGroup 6 0x46c3e6882f0c5e1b7446788d521d643e43f086a700f642fc412488980d6222430c8dcd1167046c67948919a1a046c66a400181ee09848f98039006e01ac3048d71000222446868d051a3248c42658d2111121bbc66a804523da0a6c354489184c247cc07b803700721824000806b00de35c40f988b30fb61f6444290f90d9a20044488449130a222430c8f6922320a6c98c498580d647cc01c86090d4e00dc03783cf03e60f144c282e521aa0a1c1c88363168636146e68233090605744d94b438caa209403592311c6637ec241852f11ed261607687cd24621a1c6e648b3a3e600dc01c8609000219540358079008a2094444882f8f9a48c46ab4825808a348c67947cd8b2a162c2c1859121fe1a1c71940018012233c46a888521f21f8422480790002011c0e386a7168a33f2353c6a7105d1d8e0fa8d8b1a22182c704862f0cbe233c46a90f90fc244cc00084eb1bc2071c8a88d368d4f055c119445981d20abc14043379b16344431182af04960cdc142426181ee35c413087630d4e005c00f801d003631cc0f981f901d20abc6c58d050c42149c22c46a79ae207cc0fc86a7104a045407192c101c2224414d82af11161f347b448258d4e4b34412489189622612412cd7103e607e470b84cb2582049c0748cef05360abc0228d8d00f2209488c46a79ae21a04004803711661a9c25880d1112222144c2cd9118e522ce01c803700120a6c067889121f244646a64891912207dc0fa87db111e01e403d811b038e3594319845f0a5e42fc0de8cd50392335a448c1f903ea012c02480451b4e33bc16e81088d4f00e401b803b03e607d407381150d4e1f6c03c80010096012402381c71bfa34546c68da71a76182499991511bc91a9e6b890f911223444a028d8b0da6182c11986a70652187c7064891910a18249668d151b1a4ccc9458de50eea38923b1cd7103e607e46e4804b11221d8c03c87db0fc243e446a88b3130a03a45a191a0930b132c6e648b39ae20a6c15791191b091d8e0f981f90ec522460258d7103e607e408a8891002e007c07184d11b89224608a8d711122328a3e6c7cd2231224608a863303e600e46c288b3007637145a1863309624954223426181ee35c41308115112237240258ca3002e2612651d2c11b9926163198d7103e600e46c28dcd099622ce073829b1309224608a8d710b2a162c2c185910236224445990ff1c664b0400490be930b44648a0845c916718cc6b881f30dba22cc639917101ce005c01d80390536362c305865a916718cc0259177246122466b881f31c42385c26592c1242e039c00b80391bfa0a6c6c6923121fa4462130c0f703ee07cc0fa8261116622449668e210c5e1b744c292310c12233c46a88850fc2112403c80010a1a010c02381c71a7606ec1b18de5039e477468a49859ae207dc0fc8dfd007600544c280432611326e1578f6898e7132c2688e00912335c40fb81f9002e000c00f801d19362614448936d18e526162ca81f30b16160c2c881f91b1e26146fe4c9b83e607e470489851b2d31ce0f981f919d6261466f48b381ee35c40f981f925c21d8e00b8c728d0f049c85f426181ee35c40f981f904c2012431a86871b92375c4598ce50ec6452c639c01f003a37146c2898589a2225e15780e88ec701240048017283d1a1e13086871ae91c2626884a08d0f18d4024914c84c303dc6b881f303f236746d38db50dba4c2c6c182af007203a42658daa81ef35c4002807d0012010c07b826100c61a1c38487631b3a32bc00c80791b561f8446a888726391d8e002826100c61a1c6b880f70e12225c030804300fa18d44c28019196232f46518cab1996464c8ad8607196a1d8c66749858c6a0014021807d00f21f643669227130a0b148a58dc8930b18d403e914b1c41225e002804300fa37446628daf1c7e00646394709800a00244c287091bea386a384c47519351a1e07b8005001235c43848687130a4d0464d8e1a8d0f09843438d710d020014030806301ee010c03e8897194e32f46d38d3b003201e43ec86cd244e470415e925f1c51329e03e8005008603dc130806300c235c43408687112e393c65348979c3633146d78d410032190444b80791c8a1f64912925e8e131a1c6b88681000a0984030806301ee1c246698d2b1c3636bc6a0889724be3912695c0f70e120014021800900fa38ec41b87e100f2000448080190036071c6958c9e9c7703dc13086870e12334c6b88681000a0184031925f1c76369c69d91c11c5138ee002826100c2018c6d58d3f112e38ea669c00500c6010c15e8cd31c36369c721922699a70014021807d19a633146d780190c824b7a669c005008601f46694e43800a010c03e88370fc201e400c8ca699a733046d58019283a489a384ce2f08ea385a343cd710d020014130806100c603dc021800900fa1bbc6698e431c2e1a1c15e9401000a010c07b826100c601843698e17219a33146578cab0c66489c38486cd199e233494f50cd800a010c03e801900f21f64366800504c2018c0218d6d244e3542721c00504c2018c0378d710c02188c1404cd39ae21bbc369864b1c2e35c4655801919a637d46d78d41112e3912669c475261932ae6628ca3195e334c23a88968d0f09846b886ef00de07d48a7426181ee0014021807d1ae209843438e1b1b9233bc65e80991936)) (q (ReplayFast.packedGroup 6 0xf3c03e8c7d00b2017416f8dcd284645544b140019ae20f2c2c8800103d20b342378583066e19242ca86f50d0e46d49c4869b0a4a1da438a45959ae207a4166858300020cdc6ab806f077a0f1413682710eee10c4a05806304b2165403e915f12cd1656237911519050cde6b880010d4e35c40f482cd0b0618e46ab8595058a0cda31ccda708e6368c4438daa866f35c41668583079e0f14170846f000201bc19b8687222a478c002807d0086258c0988061235a20dc3f086390032006c64f463998f234fa19bcd7103d20b342c18001066e320a2f4c115258201f22cace2108e638244438e328b0700046ab81e923e6160c00280651ae20f141e782df1042508c03e806f077a0f143bb877d086204b46f4895c8b0735a46b881e923e6000403781f303f2132c07482af11350b366ab81e91ae200041e781f703e60f140fc87630dea0cdc31c85e923e6121444682df1912508c5c28015008601a416684cb258203a408a829b055e1f32166c3c5079e0b7ca1183cb00fa01e43ed87d90d9a1fc42c181e30dbe32bc6708d2d1b7e0b343bc836916d5160e2ca858b0b0616446658db521fe20fc6a247638ec617a62f48d648ec707a40fc81f7002a1d8c0008d7123ee07a48f98d57079e0f14021806505be20843e2482f8d9a46b2410c64722cd1f164598e01235a007ca0e47638bd2355c0f4800500fa010c70b91f3243917a600085e90032006c3b1890123c6327a3b1c5e9003a35346b881e90bd2007c0f981f9055e31cc0744639803a007c0f981f9066e24046c584cb112d17a602581e9000235c40f981f90bd21f1431c833709964b0409380e9022a0a6c15780790fb244fc97491ed19d647d470446398f8a17a40258d5703d20004410826d105e22cc03c87d9227e4ba402580790fb622146b881f303f2452c3b18639053603a425884d125ce3822417c1f703f24db2410c3cf078a07d4170880110424cac0874821900222cc8a547c58bd2355c6b880010c2e1a0437586a30d4a132c14d82af1ed235c426586430dd61a0436582bd10420b7445987c4904335c426584b1009636ac6399331215a4b9a3e6cd6123da35323e2c04b00f21f6c87c8c95046117a60028d71000217a43e2806100c6185c32186810c021bac025807d00f21f6489f86cd0d961b2415e93311a5a46fc3a18dba8f8b190c34086eb079e0f1486f913a859b026416645e9809601f403c87d9227e1b346ab80010f8a1f348a585e90c72332c997826d25d11f1603e800500c61f12400c6390c8236d23e6c45b1042508c99847c59c6e452c31c8db48d4f185c34086eb0c861804364858b078a0f2c2c888508ce735c40f981f901c60384258829b055e361430a8459888e431c118433789222d1a0f4cd570012001401c80370076005c0008d7103d20cdc22c86730d4e09c43e2804b100220bc0e7888900f61f343ec913f25d122267048ceb023601da417c009000a00dc00b8d21112231c2400cdf119ce18e498a47cd8592073c8dd882a8f8b37f468a8d8d19de379430a811b26651d8e3ed87d921f244fc22e85e90c7208c46cb46a79ae200040f484590ce6002400b90bf022a35946388d748ce70024002803b08de1a1c37a84cb0ce61aa222cc0010012001422c8d70866f1a9c0f48009000a35c40008617066e0024002803b1b46369c23980171b6a1f1431c931519c11a9e12680010012001401c8d928ce7033c33946879c0211cc70b46738dea132c27944598c2e0cde34086eb0d46037435241e983d20002164c61525ad0986130891902aa24c2130c15d02ae244a0f4c00923cd03de00480050072226a000c06f1ae203dc000846f222a33e40f4847508ee38ac6398dfd04c2002401c90e284c335c40f981f923e64b040748da3024e0a6c157863519d6362c44c801d0d9e44620f4c00101ee35c4237911519f201bc0f981f91c0a11cc70d8e2f099607a48f9845883d338bc2398e1b003e11bc1e783c5001200dc0f48c8d1a3a38fc4a88cf705ca01141308075165e1f646d788010caa23dc86a90f10a5e0d348d98d4084c3071c0e48b451a8107a608a811b217e33da000cd6d01ee01bc6b881f303f209840008017003e007400d91f318e60cdc07487cd1935000613080f71ae200040f482c90d0e07a422d91f30076384c70042c981ee098400081e9059247cc01d80370072371470486dd0ec6045408d90bf19d50b2607b8261000207a46b881f703f20b2488287cd1ed238cc6e68dab0c161a9a164cdc51b4619cc0248dc519d6046c16480788f9b188497842c99b8a508c3e641e99ae231cc05581e903e607e4004804300d60194074917111120abc08a92851b1601e46378da3059233aa000c26101ee35c41e781f3078a07e421d8001105e0024021806505be22242658c89258203a408a829b055e01e48f68d8516c61f32444cdcd113a36aa343c6871b5601244444687879e0f14644868705bd22264c286351112507c44eccf30236507444e48899ae20f3c1e28888930b35c41e783c51b3a3734024863511133224a0f82de905f000407b806f281600e41404825823601e23e6c7d90fc21b3446a922726391a9e02488c08ce701bc07690bf0f9a0454093862f0dba36ac02486728003098407b806b23e600dc00081151aae046c35390bf19a91a9e444811523e600e432a806b0c12) (q (ReplayFast.packedGroup 6 0x1bea721c877085138fe36180ea9c774ef487491d49c6f35fc6c090a09c6715ec9c64e2f8b324262715c78905260f52714c3ed048a1ca41a14e25834649926c5c0df1b1538863d78eec9c371ebc73c4e17833e4df2709c679046e09fa706c405042538260fb8311213936ee0838dba9c0b090c0b883469c0305d49ef4dfd84fe017414348439086204a6fdc24322e537d6845809f1a6d37c61f6869d048a0ae26f4c5cd212537960b281750029363e20b830f0cee1ebc6ce8e790e9a363c35d915d06d537862bd820c9baf203c2144dd1a10a10a26e6c3ef231537262568d369b8b43940319298909f17d44274d2d905e1d346964dbf87920eec1a14dbb820a00526dac161002936be1878da69b570c4c38a4da784ae0daa6d1c80b10f9367618987252249366611b83469b2f1d2c88f4d93862200526c7c7290efd363684e83130c01362e2d8820c9b0b096408382e2992f16c41f78c97110210b411086ad1b07059400a4d75a5620f526b4c20b085a00dc8c24d51901e10aa6a2d1311efd350620d90da9a7f0c4c1ea4ce199c20d2268ec3ed1a3934ee8b5912a9a6f087c8458061021934c684284229a5b173420e882f043e422c3a58061249934ae00981c09a4713d47e04d2180b2192268ec2b3065f0cbc1ea4d198b9a10743d14d1582f20832688c6c70c012e162d78b849a1b0a4c3454d0590fe109a67ec3f101be0ada67cc6c30df533de20a83d4904308dc410834099e70fbc64b4cef833616fc1084ceb847e0a1a673ccd30df533963008cdf04ca0daa670c3c90571337e3a387510c01148e187852299b70fbc2164cd787da091466ac28f0565334e35e86c10c01333e203936a91f71e0c47d4ccb80924862662c6352361330630a92ce997b11c48c846ad80161ab25b1c72b16c532d62039394996316dc85145838c5e160a59ec607167907a630981e892ab0bc44aa41ab882e06aa275c01b09d532be1f0935e8ffb00643fe4cab87da4dda653c04f23c104f60f7813c8f9f07bc3e747c983e21f2204ec1f1013921960e5886498e70f8c63947918b821e425a1c4031685328e01592e6993f015c9984b4580d22d1264dc029251532661f89346992f16bc9ac447d807e11f264ac06925f9324602a91be910307cc440422183ea0882646c3eb041118e63118638990f126494048f780d623da642c0412339320e20793e69903106c363825b217931e62ce85d898e716949fe4c718b4a491c9fe4c6f8b4a109c40793fc970b10b4105809f21b905de0bb820c96c70c3c0bc8d988f2310243c84b4784ae465a5a1c5bd26a12cbe3a387510d35263e2e284170f3d26261ed82f7084526162d1902e92cf1704841907f04220d543c847798b4a1de24aec7ab12a316e42eb4949929218043c383132139252612d86c12179240606a93d28d0f19e434348f983221772459c74d06d922762db889b8b3e175a44cc6c3112f1ebc075443988720842448c5bf03260842444d0b3084521762dd87830f4e176447d88b70d5e420c8be80ed042521462eb91210f2120fe209933a905f173420e879e90430f241dc82370565200617082e5013e4db23e6c3ed0f991fc61f6839f046e1f369ad93768f8b16c41054779816607fa3b1c41b0d861e72382c74923e11a9e20e85cd01d61e7c35f91f08d0f034c1f88237073e429c14383c90106022c1a0867382ca45a2324c41d24a118e601c82af049517a630f8cc68b2b0124913458b910a43e442e45838c0a4982230c4992445116602d813f03b20702166c6810c9a1b220f4c3290465078e26286a281ef185401581e880031184000805f059901f604b81e504fd00060008c7d0b16502c07b8e1700b2336c0f1863901ee373402e805b0086162c6b881f303f217a42c1808300fa445407080e30b2a380414d84b11ed2182422c45e99ae211c47008dab1a7e18848a39115246a149c660883124de34622c1c083131d03de2c581e301ee35c41e783c510aa160c2f4800500ba016416f86730c92355a339c05919b5192602e87051aa20b0c041895e8c7303dc6b641e381ee07dc0fc846f08c2125c24e858b03c6374470d801500ba01646d788f919ed162e004802f0009078e2c5809303c516560f981f90b29078e6b881f303f2078c2cac2af01c1162e0f1846f03e607e404980e101c60a6c258858b2816017402c8f690c1611646fe8da311f233aa22cc02b08b1162e6c28dc5005619ca0f4d28b06524b2a0f1c087000903de33d8001077a0f141e580f704da1dcc13982710eee0d0c6428c97190232646438431064610845d940f783d235c42c583c501ee1a0432187690eee394a07bc1e900020f3c1e282e103c603dc23080592846165431c808300fa0f3c1de894904f20ac231cc07d077a0f1414d808304f626222cac0f7001211840f981f90b2a0a6c04180e08b2b35c407b8009008611842c19115010635c40f981f901c20abc7b48e01066e20bc411458382564b02230c00118f90cde0158615046103de002940b005e03da0f1c3cf078a0b846428dc91b3a20040f182cd800a00bca0541e39b92015c6eb81f500b2016c67281e31a620b3c41b8ac110de0214230819313c507a66b886f5000207a400281f703f23244017801483d335c437a8001001207a4166808319210b360f981f901c21a7c07141e99ae21bac1e286f50002) (ReplayFast.packedGroup 6 0x22c2a2dc3f925822ae2a2cc59d0b3630eaa2bc57d0291410e2dd83fb208534ae1ed89568e47003c695471d8e461c72a2acc73101e4b02a29c091026951460d4826306dd513e0b7820c90bf100442f544d8b5e082a8d9c0592366025aa25c39304ae499c41f54498c46092a1a7cc850496188c26941bb869e0f52084c1090375511e1f58411086543361cf90cca29b08e48a6436581b205ac102434f86ca0d3a9afc3f726bd045e7588e69022e3b7a967c00b259d042e005800902150426009801102110d3e0a2918285ab0d3c16a4727860e1004393420187c2168c1005443827e086a9dbc5b102d6510a4c4c1a1131123164628b42a6df1cac9b74397872e4edaa22c02f03cd362e1f88d8a82ef16bc1f880d902ed2a6e0a98a9a85af104c16b4f6183963d82a21c0db040d50ee18a943a9197232c1285441a66646fa6e4c5871b91217e40e885f227550fe14583df0fcd33f634f8cfca2770c1c1bc913aa87b1274905543b87262d1aa1cc00b0026060aa1bc55909f1394e2098257081217045a38e5306d54aa61f592a888670e942194d5186fa3544657543586fa3bfaa0ec239283950ce1bb8d30a8631abca07542f84760ac29afc37726bd50b636d8f80a85708ec13f5429875219e414254278026004408654258e9a1e8aa11c4ab0b2d497e9fb925ea8430de41ae541f8b5a165c25f852ca83b037415854198f4a4dd298ec4092639505618b836aa827095c2099080a81f095c20990bc92230ff448845098a121c52803c7650ede1c52778cef1200e046c74f54098f0e0c641ea4e3ba10641fc71d54078d5e1e3a8bac40d07d245d254dc15715355016407935aa8070df49188caea80308e40468286a7fb08e406e82b4a16f103c85b48ff832a23fa9efc31506d94f360c981d285d3420c83f91d5277a03b417447d58faa10aa9d7c39306d50ba635782e8a1d7105c875539587720db29c6d08519dd1e5620485c1081a095c1c5938d272a207c3d2890f08620ee41dd836b0f2a0b829d0c67b05094e56209825707164e3440f890f0f224ef439886af27994e361c584090b82475410880ed03124e0e9c1883ea70b1ecc3cf538387922d1a94fd29f10214dde3d7915093130c545a342db87ee262214cc2db053141f612b840f20f90b4612682d091ff100c39b88ff16854db613182dea6d70c5c8b7c72322dd0b5e841907f1c8a0f2471d42d385ae0ecc169535f90e621e4211535b87c2168c0ae81fca6b30fdc2134e3b881238ea677c40119dd4d463fc81fc8e4f066c2df835d27060842390c05902191c7639386008bd71c842f5871c854f0f6c1535347810e15b2688c6c51a214d06004817ea67b0d1401e8342a6770b94170806322d94cce007800901c94cc62e084090421259e2048966a3ab10248ea532b8b5a136c2c6852ca63b109c8429138a6330f9c8b2531580ce0ba2986c295019248ea984c279068d4bfe35780ed05c54bf60d9939e9fb705d4124c249068d244648887929d933fac7ed82a51d911a9631186a4a5e3096c17152e9861e1ca43928ce48e7b1e2439e52e7836606b400a4357880617043c88357042134fe3c38d3ea5c300dc01c8346a15b00dc85652d7883a37d2967c00902190a6605182989a43348404b4e018b620fbc70052cd87de05d485652cb86aa0742960c3db08514afe40e929f9012074a6c1ccf307de07cc2d892c511021ab46c18cdaa5331c5c0a58518a28310548a0528b8e563732722c5c10812420c83f8e44a503105c9d7526f8682189c1a25155882a455267bc30f19ed499613f828700ba099a930c03102fd210e42182a8a14705c485141bb80c206ea92ec5cb04454956207908aa4a3093413e524d8cf21c0a91cc6bf0f391a5635d86949bfb031c6fe8014a463203c2135227806e45e2912c4fd087316fc21c521d8b4648728c3d187001245ca911c5a307ba48760aa81fca433016402e82dea42f06a49cf51f787da090c8a6517f87da090c8bf51f5881e10ca729c7310312394a8f9c0b303f536ae2c380c701511d1628287450e4a36aa8f8c4711d2942062049080a3db0c3c1b44d2180b634828f3c21f00c2422a8f0c3ed02ea036410251dd8b0a087a167cf711dbe0b3c7c25189a312086a8e2c3c9056146fe0178096a377052c1a051b3801604228d8c059231146b628585969c9f16fc2048b430336393a8cec33107a9465e1f6824302ea0d028c8c30f0e9a0daa8c5c05b038145fe01782b0a1030a3c16f90bd01da1abc84091d48f9b09143e65171881a41ea8b3c28704fe01748bf515f80ba4afa8adc031068d420684093bca2ab06cc9c250df8836437a8a8c74d105d16f62de8cb4a29f106484e4cd78d3a335a8a6c0d9056145063a981b706d944ee0c8835c9a2b16bc68a51398b8244aa874c30f1c5242843c390e8a2630fdc1bd8426a23f0dec1cf8f96a20b43fc0e0471f90521c7a6e2c5cd083a371287fc311027e0d0287ec3c9069143ae3ad87a2a1d30c3c85084130f12339234ac6950d1505ce3958173068d1e5639886af0f29439605590e3846e0ad286fc6c70d8a3632866c729047e0d1a863c69f05691a9e07586bb0d4d42fe39893a0a15b08f41a050a3847a0d1a817c41b0d8e0b843298d189a0b0f743bc49119a0a2442729c7911c9f42041084e458f224cf41084e438ff20bdc72146fb8cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x34f4162848b264e351a2a4c785237234f402b8c9f11de472415e852f0a7e351a22fc6350f121e1402991ff2382094c8e48df31bf20af4906445d84d6354a04ac26b04ea4a146ee8db3119e221404a862d0c6a2daca95409584d609d49428ddd0d9a1e1c3c2809508ba09541a6807f08be19442a4875c88bf44fc36691c904aa0d3412982bd0f0e1e1422f875d0c96458c711445f8f121e14297845f17c101fe13a8d5f250a1b3403f8d7c88bb02541359285227e4b5422e8da899c7150c99b4b6b879a0f1c135827523720dac3c48787237a18046d286271b72326c685854308b1025604a90d916d52f869068e2296d709ac5b5409584d602545b5cd6700ae354a39fcde700ae368231fcdad00ae386204ac26b04ea02546a98d5f06a635f204ac3cd078e09ac13a836b250a3774366878907a21e1404a82df0c7e1cfc91a82c508c633ea39fc7890f0a338c16384631b6d18fe1288b6b090e36b204ac26b250a1b3404a82511aa502561358275250a37743c48785057a02546de82c51ca2118e32686d0812b09ac6a9826b04ea4a146ee82c5057a0f341e3836b00b618fc5f0809501261e243c38785021a1c8c29784630e7e180436887070c4e39325f0c26b04ea0f341e3836b17c137763668d9f1b8648fc69992971bba0d4c8f28dcb25ab122c96a5297a27e46e48b18dcaa50b09ac13c88cd250a374c6cf8635251a376c33086092386371a942c27904d623346d98d6ea41b192c36851bd8f121e1c314860091970af4368467d858a19f44654def9b620d4c1e883c70c9a0b8472082c509162daa6d9c0330f121e1c6f78db30c521804316864d117e446c72492851c6936ce3c487871b661804316864d252e446c7054db38c46189c90686351b6636e437191bca41b22fc9468e4a9bdf37bca95928d2a5a37fc713920d0dce1dbc716552da51a545c70786630dce1dbc70a552b8c6618d46d455298cc61b4c0884def80661e243c386290c0218b445f928d092e470c22a8e4b098a38e26f5cdef10aa37aa66ecd531ab648d466e55278c12181c70746cf8c82329c3678336aa4b4b74a91c03304fd54861508230aa3f235c91a551da24e165a9cdc7ab2735546e3dc93b4aa3326943478994aa2f182423891a0aa2b0fac10246658b5a199429655138f5625746119358aa23055494f921caa1f1acc47d550d89ce1a7c37f50df8f0a437a9c2c4112709542e0c8912b06f24afa11ac0270c2608d2a84c3ed213a38ac365550785422d32a82c3cb078a0da2419c7870f1218023f6cca7017a1fb4419550381aa135aa80c059012d48be00c922ea9ff007403c54fd808e01ea477c64111dd53ee150822ea04b3da4812940586523c526ebcdd720dd4d06a028422905300449a045eb905217aaa7cc8ad0ba953de0c894f588020cd2a79ccaf0e82224247fc30711fd53c617c92c0a9df10642e6929b043e067c6dd54ed8dd21f4c45e442585f21092a75c41b0f3953a63238464a9cf44842b754e58b3e24daa6ac3e103f94fd62038850a0fb0e2c83e5191871246428f9c5a523e5363e1c48d8e9c270e7c70946ad83e61ab28fac3dd29a926261c88988a1470e748514e1787d647d20b1c1631c2d2d8e1f78b6283d3009c0f4450987c24fd218cc3190a11538e1e780010d1a0ef415b54e1803a3da28e5c05723952176204885c842b170410a529180c24a4295ec0612579468e33591a2900b015c4024c7187c631c2a6fc3ef1bca364c1a454dd88062da2a04c1f7281111ae2a1846aa9b70ff41fc83f716e953661f181fea9af0edc1b654d587c62ce20b9c3a102e5534e007800901d153462dc85bb0b6e2c1aa2ec0f328b9533e1fd8890a99b019c8ca4e0d81e63832235c06908d5532e007800901c151ce32a86009d5716ec9f04117822e51cc72e811d1d55521ea438ee4a9930c4c803462b8e5218aaa63cce108a518ae122862aa98b16e4634548fa91e14b2a61c3e303f9518ea31890ea9830f041db8342a97f15bc611842aa97b12d475c54bb828605fa6fdc3ed056637ec15b54b987fa23eaa5bd2e122e5028e05183d49a2b0fbc68a528f8a064a3a67bc1f519ed31be1f18c6ea96b379421654b3815652c61ee81fea95f16742cd8c06a95b4bec26b54ab809632f252ad2e12309291e52a8a4705e2290252ac2f705da2952a54c2a1053e3b5aa53d0fb08a244a43128346a94b186c22b54a38b363062a50c3db1571527e84292c0a93b25644b582eb1319526e2cf859d0b362a2a670c04119c121462dc8850a9330fbc0ba803b0409525ea378f7ea35b0c441e68313235952561f78d931bca0d12a49c1890669524620283349287250c4a0548fa1f60d1a4a1c92b18e6250aa46c0b31459522e0688014a51f0c44947548982d214b2a43cf7f023639c2a42c72d0685520e2cf859d151952062ce8994a8ff167ca3ec59b153d51ee04981349b6b00dc6da54798ff231ca9aec3ed26b951de3108450a8eb0f041db83488eaf105c3ab9414a8e7046c08c8e58a8e30f741ed8a508faf206410843358b761f5c108432f866a0cba953c785061e4a9a670c3ed007600fc670546f9d720474738546d8bfa142a8f6c06100c647b2a35c59d15e951a62ce8c08a8cf0fbc0f994659b260f527bac2c705863dd2a31c8710bb11f1606a87c4a8c3027c01780e4a8bf45ac109545d880a) (ReplayFast.packedGroup 6 0x1240f886350f120afc23784831b9637fc9178619003e364465f8e1f0962188c15786aa857f549c18195271b8e37fc2a28e0b03df1b7432e409d809207c404a809d08de11dc23a839f03de371c0c68dce83df48d48e481ef031a37fc2a28e0a831b063464241ef9c6a38649938cf4831b01041e883bf0a7d04f630286071c9638e49828e26813b07c404a845d1ab602743b8818d027a22d470a418d803e0ce204ec1f108ba112409e809d1af104f6024809503e211746ad88d50fc248bc466913f239248d431a8255069a165415e8e0b19da32ec04f813d238234e4030818d1bfe23bc8fd852f022a076c03c801b1a2506363c4878508c504f670587890f0a4834708409d809202540f8845d1ab6112446a87e1245e233c44288d911a6549c2ca82bf246a18d412a83ff06ea1e0400f8d9123de326c288850f04a2065c0f782f505e20bb404e88c706161c1c38c8691027a129c3e1818d0f9e137209ec549096e0ed445083e5102e07ea04ec09503e211746ad844911aa1f8400f88cf110a0124128952723de143c64d8d91245e23b42ca82bf246a18d412a83750be212942a488610e360c1c1ae91c103a6201c04e813d0f850d760f88595012a356c1ba8635009209541ff88d50fc2094400f8197060e0bc41e3913b06ba06240ca83a515d6212c60f454990161f240e9818d0f851126a939322867318243c383390c4e1cbc286844921824c8a22ecd5b009247242a48e350a9207c48de8595057a012404a864b0c7e48bc71e845d0c322cf43168e310c72330a316c6290f120ce411b8e4b19a21344355445d83e2025431a804904aa48d42a491bd0c9618b42ca82bd0c7e38f48e0922f069a1e14466913f11de14bc088839f012a09dc32b845d0ca2327232bc6511949117613b807f0b120f1c030921b03b6117408a8df5292d117603c845d0ca318e43bd87028c7f1e143f088d52a5118b68de864d1c3115260f880492392152446a87e1245e18b42ca82bd012a0f441df878502221bbc99282b7073e3212316d3251999152602491c9237a01040f8809504ee18642a4864b110e39222a4c619009247248de862d0c9a1522316d1bd0cae4c1472446198dc633122a4d1bd0b2a0af43c295290cad15163c483d1078e1e14326932705be1b4229fd325110e0ada0f8c09504ee35ba0f7c1ef03e21f2a23ec13f03ba070222fd1772519117600c801b1941111e98b88d2860711dc3304301896a111a128c477260d093e29392fa84971acc5fe409580fe0a14335807f050a1874419407f84d609d403f80950602092c23791b908ba46f497d91c30a4e093c6f38da90a7e34f2127d1b908ba149c8e18251077e0f341a2864b2a560f1c1b487650e9e158c218824f119a1b341818dc31b4237cc39f91c886070c0c6cf8d2f1a1636e46e081cb064a10844f4430380ae224c69991c91a8d093e12783030cb91176a95845d08e234e46d28de31b8e48fc36688cd0eca1d8470a95270dce197222ed52b1bce372c6d48d3d1bfe48fc30486cd119a197437387651c59093e3c387850eba1d94325824f0cb9092e180809500fe11bc13a826b077e0f1c3c2845d2a56092c22f847d1bce372c6d48d3d1bfe48fc30486cd119a197436986e71c5a179421787bc88fb11c46b1424b8b12163c2a58033077e0f3431492fb08aa470c2868527068a092c6c5847d1bf236f46a58d2510ca395a23ec3bf079a0d14a9583c706d211f46d08d351bce343c6fb83590a6604ec4028ba502a629d223ec47d1a5e36a46858db906aa14cc1928ba488fb0d4c23e8d4919fe34f430383250e0e23c48f2447d88fa14cc29fce2710ca345a23ec35317f111766b5805f0602025403f846f04d600cc1e885930b120f1c1e6858f0c320b8422e920b0292087c00a810f01524c946ad8d7d19ba35dc6b186310d9a1b7430491f888bb017c13583cd078e09d4180809500fe11bc13c803307a2164c1df85810f0a163c0488129025610bc10580a9002a052493684690c5a17d423e85510aaa060419f95270efe1ef4369865d119a1b3466e43039bb21b6c6ef430180fe11bc671826b04ea01fc04a846f00660c0422e92fb25ba1514293830288bb358c2388d66860311bc01983c7079a0c041b5845903be4b740df830308ba117e70c84711c0511762c483c70252422a181d52b08de00cc1e883bf079a18a497d8455238614341a2824b01ae0adc34688551c7a09446f5863f1b5a346c71c83530e0e095419288f0860311bc01992dd0606379c6e58da9022a1d947168e190dce1084094830119e10c0ea95846f0f0e1e142388303237a1d746e38da5069a1d943b091e51c2a094436686e723f10c0e3a8864b0bea00cc96e811507a20efc1e684590eca1d841a2824b053609441818dc71b9e215493482b6860754ac127865d11a2214c181845d0842360222ecda11be61cfc3e042518c0a181ca938e3910aa392a127c6e70dba395204ac2791add01fe13a826b04f20f1c1e692850d9a02546f68db11ba6093c6a1807f1c3a46e42458e4706d637bc235407f812a09e494286cd04d636c46e9913f0f0a015c64f91e511de472415e834d00fe14bc29f8e40849f1e243c2805323fe0d448e4862d049e232c7204095a50a44fc366827504d60f1c1e68ddd012a0da422e92350c6a117c69a8cd90a92352c1a991e504a2)) (q (ReplayFast.packedGroup 6 0x1e244f34cb386f64c72656c3231af127be00c8cad1b0e32cc1528dd493cf19ac90a49c38396279c4e1819b13dd37be02494fe9b3750fc43b4d958032182c3038d9a999318cc1814cad803233246568d9499930a8414f8cc89bdb027c01b908e8cb71dec6c0460d8dc6183401582a10cb532b61518cac970731445c786b3189901fe03f8b829bd704ac8df4b0d82322c326f3c03100b6076404b4de387ba167c75581fe96d70df45b541fb82aa07ea6efc2fd18d13776209828f061e428470481f929c642b400a91ed26d9376e1e483bb06812c3614f8b0c9bb30314a454dd3819a425a311cf311cd6072477f40518c46331a001c0510006452a6e7c00d235d372e0a5906e9b8f0e1c9694dc386ea0b5a6e0c2f7258136f61478da49b73040c9f54db7861e39126d9c2fd297d308e2cf895d18460d726d8d2a3117136b61ec837d084d36a61c48e449b4b10649a54da18ea62cf26cfd043234a0b1c47d4d99a8c632d26c8c5cb08c535de2e2879a86bb0f741ae4d679ce23e3c0e78f049ac716042c485e69a6b03b469a4d538a663df26a5c7a71a8534962058d249a930e0c8864d478b7232d26a1c4072a1d34de1f493c09a6b3dd41674d3381a60ac2697c3e3243934961c192e29a3710244484d0f8dbe3f02685c3eb257533fe152829f200533ee3478cce99eb1ee49544c9b87a2326a678c0d709a933b620a821e99d33e0c2108f9299bb0244a14438d871a42e266cc7ab2971334669894ce8ee30f9c3b8478f8b721e3a666c40311f5331631f8508998753e463944638206118a65fc0ab026532ee3d885e6996f0feca784ca587f210a2650cf9b297a3ee264ed4ed0add30be3d38c2e993700641594c2f881223ea613c14b015607ea5f0c3eb085d2e96081929a900b167c4024b6ba99e4214a0d4b3d87264f4253ac3dd2a2123c62b8843891cb167c1ee91a491b353e49ad48d183364892452c4111149232e3d983a2917f03ac3b28d18916b11d474748b38eee1da441748a58f664eaa430c7fd299d212e36193dc8f83106c3e048199846109a408d4791171203e2bd852c90171074173480782ae542a402c5d5115a14223fec8190ba91fd620294f28f9f0f9c3da841127651f2620a81a525c51f0636182e48f0316c406a820c8ee30e0c95c469187ce1a423aec41d27cd1d462d893c48e9f0c3c20b88b28e7f11cc7394719883a34da352c80f03f91a4618783830689195e20793b28ca30e7c6cc463f915a15ba31cc417232118b639886278b724e6a30ccec30dca3ac22f8c40f2635164e20691488a93239407cc7f501f115162108f7c8a7f3e2c2108f7a8a530a8419b451185ba0432287c41927cd13762bd842c89a7474c6c844638832422a22fc29f0d9d117623b91f088970f9ca8d44498832087a1f2c811114a145a1aec3fd084d0cfe289844a8603011c18043398d9a44fc94482548617012c00e91528607182c32f4301803a073403d42cd87d64d520c6c60d03190afe307952084a31e3462b41f1858a16520f7c11d00924b7a0f1c7890c861e14364418d804a0c0209ec34d0a5e116204ec04b0036073c03d40958842309a03fcc2f0d6630aa035c7890dea1a8a00cc095003211bc8e381e28033078c0c68019013a0254134826d0caa01fc311823b048201ac15f8d6f027a07c40f7866311aa1f846948047039a09420f8cdc31a66011c0e686632452094209ec1f1027a37520f8c6d30f121e140f842bf822a164c2c082bf023a046c87884d31986461467a42bfa1e2373a035c09500fe188c32a809d04d209b40358dd31b8637546e7813d21e20b3209ec7890f0a1b4c36a86c91bb101ae04a807f048208ec311806b0caa063404e82690f121e1498f813d057e0b340f7cd35008e07bc33142cd8cc623543f091eb1a510afe36981f18dc61b743648e48831b358c00cc019031a02520f1c0191acd06363148d6700ff1e243c39472803301fc63f8019027b02541368d6e803302543c487870c6611d400c862922ba04f43c491cd0cc61b4c0c6911b1c6a078c724418d8f1237540f18dce827b11d4319804b22ed006623a804b012a09a409e80191b86378c6fb818d047a08dca8b81ef803e233c46a88850fc2364403c84b1022a047408d8cb7230a33a200cc04b197a00620c6c6270f0e1cbc2869517218207ba00cc13d1c1e00640e381cf039a344c69c852921d9006609e8e0f1b8e11d4319804b0032225443787e311aa01ec3fe88bf003632ec7038d13067e18e200cc13d1c1e189c04a8dc708ea18cc025818d1a72006465d81f111aa1f8403d801b1a260cfc96341f18f1222fc3318e070da60afa00cc4750f0e006408e87fd029a1f8470388d52236331c705418d99221d84708413d88ea18cc025845e812b354c04a809d80fe31fa04ac0950eea07c40c6952703e2027436688cd260204f215fc2af0d4906360f8813d08ea027436688cd012a1dd40c6922d1bb5063604a81f1013a20dc3f086cd119a04f423a8775009248bc30c81f1012a4684303862d031a38e20f7c60908ee47ba09ec09d0d9a23340f88635012a1dd415f91bd027a07bc1cf818c83df373c70c864d03de38d215fc0950eea027436688cd03e2549c15f82cd08ee380a166c6350cbe1b4c02487851b9e386446086191c6a0b3471842bf812a1dd404e86cd119a20dc3f08831110a) (q (ReplayFast.packedGroup 6 0x3ecc1188fc90c6a04f48e492351fa23bac993833988f63efa09ec01d10621b3487c813d26260afc2378ec1222a3f32118c0231f6608c412aceeb04a722347df423180463ecc23f8647003a11ac7a08ccb03d31df47ca40f781ee3f22092c0490c6a11dc2ca86cd027903de037822501ed008e1128125004603de3be9250804703dc23781250c82015c0f48fa500563efc011827b1f2a08c441881d9a1f24b940ec423184a6329c8ff82bd1dd63d0402c924b25b907a607b846f024a00d430d84570a1a470c8f18fd51e1a07a419485ea81ef04943208057044a08c473d8fbf0046127c07b8fa510aa4bb47e682b51d820a948c7894f10461b348e482531fa20bd43788b3e81ef04941188e7b08b603dc6f74231824a190402b801d1f7e08c4760914b023a07bc3078645057a3f3459b8fd08463007409292ed1f4a185412a882311060afc1188ca31f9a0a6c25891f084ab190402b86cd2392094c6538fd1057a3bac3788111024e027c08791fb00c2476a092cfc904aa3efc0929313253a208a12acfc90c820894126846f08ea11c473d8fbf1f4a008c092803500fa4c4c02c88231dd61b3465341259f9208941268ec1024a11bc23a84711cf63e94011802f098e01f40719333250e16bc1f8852708590496760864100ae049473d801d027a1b346c485951dd60af4093809f021a01847a08339239601ea09ec01d0c161f6441188cd00f208c417d865e824b182c94986cd024a48d477540238c8204ac0948ec11dd60a7c0118ca70fda1b3c41884b11f4a43e464391191f9103de09e8f0d01ee07663b98fd4827b190402b81d91062223c12a813d11dd37be7d9827b1e8247447ca46459bde456432251f18dea1aa28f6cf0d03b2233a600cf951f0e3f6421b8421180147ae3a3831706d9476600484669bff087410d857b1bfd130e22a8457098612e428d8596a3a7003400481c0a39b07dc9c994e2a3831eac50451bd9ec614228dcc3dd18d13b2e35f8e7899ff33fc76551ad89ce540a8a7c38923590aae00c82aa9bab17346ea4d6b881a38f25b5c3d916d507ee2d181fa8caf0f9c32b433f83ea453a014c029067d23fe1bc88fe9a8f1e9c6a34759801a1d626a4c40b1a911d3e1c4874e80d7185c0354235865208d24c7c7b1131d13062608d6a99370efc64d4d0d8d3234328d7c48724b1341e00c8d069bfb03646fe494999ae252264bd2c5192d46b620992e8a32351dca63517787de52d28b5c3cb2359454e1ec935ea1d30e24874514b80464cba197c019065d45261d0936e8d4f1ebc35347558b921d543cf5143862e1c520b7c16f1b1544ee1fd8dc0a23710443d982e69c874764721929a99fb0a3c67e48199032175a885c0d7218d3d1e20d83d49a670fc46994ee99e8e506a76ed1d5058e4ef269ac46f08ea495c7da4c75804631d411842cf9a6a0b3c77482c51db943de02991c91fa247047e250f187f650cc6774dd787ba375a876c3fd21d91de61f08778a1db1eaca62486d8d1e21b286cc50b2691430628d91569fdb0f742d281fc9ec71fe445c889c86930d243ba83409b5f0e146d74f4790ea420c83f8f469d631fe42844eaf9ec63af4152c2a51d5e0a847584feb8b7644aa7f0c2eb08453d3e1ee923124453d1e8ea92ff277931c61758c708f2716e43c943538ed620ba1a8cf4f06a20d4c7a3435186b20d447f04f4f9fda0d447a742c1a0fe21a416087929fbb16ec7064815902a4d3a666c6af19993b4e7ee8feb053e3b4a707c5bf0326383a856c07303ad42963f390f69f070f84a014f6b85e24d027b1c2a51ed60a7c7c142a5854a0a8c7b14369876e0da284bc30728411c9e1bb87269fc736ec94d4f7daa32255a78acf151cca3d440e78ef69e2b3df473081cd1e293df60e581c91d153dd61728cc705bd23ce1aa88f29e8b36ec17240e3801e00240714eaba2d6084272bc30f070e0d1272ac3f905d651526e8c3fb05e237447064e518b3a4692726c1930669392e20c810304351c662e687189c931d2436394ea9977171465d4e4785d6450a721c0fb211d39062db87d09c7b0e945f0475980260044a4a47558eb21d543004e398b3e257271ad18b001a4b72718c3dd0162390ca6c4e2d86fa383a713c7ab1b59388e3d58e0680a30a3c16f90af00a20ac22a4c5490d711a961ee86a506b9387e0eb8da3084d38762e382209c33062484185dc9c2b17243cd4e118b8e41ac847821e9c1f0fec705d2bf0421381e1fe8850855b064c91242ab85560ab41ea484d8b8a0442169c84d05a50d461aa83511fc50d4e7a783531e89270e19089c28a23018c28840bf854602fa701d08b1bff0edc1054ce58bf60e2418785fd0bea33924c7c74d131d1aae34086aa904b0114412458b8392162a6fcc06508cd37de91a9159266937563c2841d214936562d484e50bcd35e60d081a91bb11f5e2dd87d70ba932463d6833491e7324429988f29ae7049c8c24d6b8d0602842574d5b8b921d2c3cd4d4f87124432656c5272215196e6c0865b0bca35aa32dc3bf0cb60f1c21780190cb636043b78cad1ad636043c287bd0da635e43b78d950eca1bcc37b8dd50cba233c87c80191ab6353ca7d8d729be700d42294dd58c6218bc7284cad995a353a2c5c01d29f9076609f81d90062162a6afc37726b132b66568d5e9b0f2ee4590868f179d35e66b789e78f0e) (ReplayFast.packedGroup 6 0x3e94139826d04e239ec7b68f871f2a007c02084731f663efc244888d1e823bac0e6933503b21f6a020c09d1e1a006c7d2826d1eda18541398e7b04e23e547c380751f66012c8a58ec100821f6c87c80a31f7d010600d8fa5003e209418080408147006c7d2826d1eda18547c382731cf601d47d9804b22963b0400f82bf066e3f3414d84cb23e101d600d8fa504e639ec00f82711f2a3e1c1368f6d01461f6c44290f919460afc19b92e509623f3414d8fd50eda48447ec8fd10dbe3efc24280751801028e00d8fa504e639ec00f8f87104a095204ec01b1f4a09cc73d801f04e23e547c3826d1eda073c164882b0fc24cd4775807704a63eca03bc473013901d600d8fa50dea3e1c2948fcc808709e47c380231ed900761358f768037006c00e91e31f9101067a08ded1dd50076020801b0a563f5400e8607007e149c89492fb27123e1c2588f6d1f9a1b8c1508323045e209c87c88db119e505c349401d803600741278f6c803b3e5400d852b1faa181c01f804301ee3ddc1378f871cf600742939129271212c47e682bf0dc60a8441390f911b6233c34985ed0cbd010e021804581ee3dda021c26f1cf611d403a401b80363e1a020c48f1f7d00ae8e38f768037006c0228f6d0082010c775802b1f923c3424b91c31faa3efc094827504d64b747ca8f7710ca3d02034c10d042e028a02bd1631eed006e0228f6d00863bac0158f0d1af635f473d801b00ae02fc7d9806908de4bec87d8fbf0a4212e497a8df880d33ddc73d8fc91f7e01a403b864d1fa102fe73d8fbf00563f24786801b008a3db409e8fcd029a047405f413d8082221a03bc6350092010416288c103de18147608fcd09a20abc6b9405780563f24786801b008a3db402b8fcd00ee3ecc0a6811d1f7e02fe9928ec080ef010c77586551f7e01a623d91aa80af01147b68041110e3efa022c0431dd600ac7e48f0d004e011403b8fcd0c42015c46790f926264464760829b007613446b98fbe80af39ec0118f771f9201a47d984750096015c7df91070dba3b047e8809f024e1442034c0231eee3f24112865500d202fc32a8063265a0b74340828706c211b488486d10dda1d5203bce7b00463ddc7e48027044a1b8c15f882b21f21f8446780571f66195403483030b1618bc7a08fd128224cb2034c46f2355015e23a8cc8808b008c7bb8fc9008a43e446780571f9a1b8c03480771f6501a6031926280af21547df4045a626446415f8ec105363f3426891b68087015c0218e7b09263efa021c05708de010c7b6802b1f923c3401380450236209488380690fb61f847608fcd21f2235431084d122320a6c35580bf9fa218bc36e830280af010c7b680231eee00ac7e48f0d004e015c7e686e3057e43e4467802b1f9201d403bc60b0c661972034c02b1f92010c7b68f0d004e0afc41587e10dc6008c7bb84eb26163d0464a8fb280af010c7b680231eee00ac7e48f0d004e015c1638fd10c9e0af43058621222a3b0408c809926260a7c63a882b09621f8422a8009006a099c73d828709d60d8c7a0405780ae39ec022811b00ee3f3488a8ec1161a441c03486dd08ea00247e892571f6501de37182bf05420bfa02bc0231eee00d40348ec100ae01d68e38fb280d3182c08c8099161a0a7c63a86e3096246d47e640578c66182c88a8fcd0dc6503415f40439e1a18a4021802100363b0473d8fbf092649a2021c0431cf609ac0218e7b0c5200ac7e48f77246a20c43f58fbf0926215487d92691f9a12c47608119013202fa021c629008200ac7e48f0d1af635f408d8043039e07247ca8f4104d23ddc91a88370fc2065c7df846f08ea130c7d9853d266d010e021805706723eca02bc04308de046c314814d00ee3f347e88fbf0d02131437786a2808737dc7bb811b21f6471c7d9814d1f9a13147df402b9e1a00ac7758f8700863ecc2308e7b00364bac7bb80231eda440c0348f41199609dc7ca40439f0e00ac7758f0d1f7e4bb42488ec10042010c7bb805721f604f47b6405780863ddc9768ec10132046425884c51f9a02fc3f7882b04da463c7b64043a5da3b04248864100463db497c90fb1f9a12c415187ec80573c3402b80591cf63e1c021849523ae3f5401581e880af3c341168f6d04da3ddc8818fb300ae125497d85251faa3e1c13c82771cf63e54015c01b064a3efc01592ed1d82047403a87df10ce1ddc1c08fd8845b3c3407b8f771f0e3efc976888d1d823ecc09ec29f004e09cc73d811d009609c47ca802b045903de0118f8680fb458c7d9402b839e478c78640239f7e03dc73d80231f6600ac7d284611f9218d430591af1fa21b7403e951f1dd501f607b8e7b00463ecc0158fa508c200d4240805f044a0934094807c805703dc73d813d1dd63efc094813d1dd600ac07b8e7b00463ecc44691af1f9208c488c88230d9a43dc22dd2d51e8108c614d82a1053e3f3476084cb28c104f60118fb301ee39ec02f8225049a04f4760802f046204547df848721ea01f2118c02b1f7e03dc73d813d1d82013c16180ed00463ecc02f824d090e46bc6f5812b1fa20b8c8e4895f106243e415f8fcd0996258421e89650aa649b209ec04f01ee39ec0118fb324d6208c36691c91f7e04968d78fd081ef03dc09e8fa50c2a01240118fb30c6a11dc306812511823f3415e8fd119123efa09ec0490046)))) (q (q (ReplayFast.packedGroup 6 0x10443d993b2855742bc1588051062e0aaa367c1910fad1b3616b88b68d571ecc95446938e623494a668d488d0316ac99c842d006e027e20a822d013e41aa338c40b07162f82330c3ed0cde1ca4122869d056a4d743158703006e131c8bc465f90be44aa32ec3fd05e641d465a4655828a1902322c2f307f231a2320c067038118d666982e48c5f0a3c20d86c30ec642f499d87110ca64e74857461f821e3bb21abc4090f0607b4841907f06ae21a230ac30f070a394a132c28f082642848408d3f193609949ce4611902231e2307c3f1046e335414791f7214e05b41ce834706820f0418883130c3e420466388008c1b0f0c722460588160e0c6db4351869a37141a845ed846e4e8a2f5c6710e05170639586908b471dfc33791430c01165638e877f0cde4dac300458b852a4b9a2a9c2bb2115144620785cb0a2217c229ec5cb27e6088a295c7312709036e06480db002914a620e8e4282c708249e983b9076e0334060816289031d4406a85b1276e057c24040bf817e4fa40b5815f057514962e584ff0b5e07cc10e908b1c064fcc1e392328a430fc49b940bf834e4f9c9f480bf07820edc07f842d28ae374a288cded043d141e20887b521a513ae28381af02ca49e226ec6bf1ab513463d6856e835306a4262c09103cd06a60d081a91ba5058e0b182bb1c4a086a24fc2bb1bfd120610583b70576086c70181a30902389215dc0ff057512569f584890575124e20c8dbb0435124624484150b5e086c84581ad0b0e374c1188484891303fc9f2448787024a6a242d0dd240512062c38230870303fc1c0447fa5ce116223dc40f014649f2235c7ab084d1186207843488b706249ca44258dc23eb21f2c4ab0c010e0607d90dd0ea10d8e23284670bea002422a436187124e3a19cd1d908a50cde1ee837d248e32ba198c37b1e9d0c0e0ca915286031c5c28a42ff8b4605541f2922285930c3c8a041ab861e0e1c0d542c58b8e16ac2f342bf90fe32da14fcb9101e62bea13bcdbb044509c61fe878305160f6c85242678826095c1708ee907920dd47294255a10641fc76e4253832e22b43bc424f88264f3a118cdd3254202a2117d4a919fd08b62e392e7043d07c6262947683df0f6c21241e988162d1c9e8825707921cc4a0382e083cb16e42dd8b0283b30bc463441978b3a25420c6c3db21d905f600a817d0306031ca26414d87e2082a09ec10305c504963d88d768213042409289b302ba2832092c15302ae2a1a084ca6313d605545da40f786521c7c119405380a647a205fc205040e0edc051c57b043d02761ec90ec80fb1d2c68c407b9f121bdc7bf407987de1f1203bd12b210a41b203ac3d921e101a681c905d08ee3a7a024d07f21061704024821080af1d841a1404fa2ae165a024d3870f2101163d589a88083090c6c9402b820e041400a92e72875009633c8023aa460a1200ec04d01321fca00dc0411f92006c7d2802508ee39ec7df84711f6646bc7e8846f008a18247c386dd11ae01047e4801b1f4a009423b8e7b1f7e11c47d980231eda3e1c8d7802b0a863d0487b801c805701047e4801b1f4a009423b8e7b08e23ecc237926c804701247ca802508de006c7d280411f9211c47d9804508ee39ec01181df03c23d04786913310461b348ff802a80470094237801b1f4a01047e48fbf08e23ecc23b8e7b00be37ac7608f8700823f2400d8fa5004a11dc73d8fbf08e23ecc8d78fd108de182436e8022809301047e4801b1f4a009423b8e7b1f7e11c47d991af1fa2017c237860903ca37ac7c38ec10dba09d47b68023a5b2008c14f88271eee214c32a88dd23563baa012cfbf009e39ec0128fb300960122012c4830049015626e821e809f009424e8fbe804b013c7c388d50fc2233436680551f66006c7d280251cf6007c0208fc9104a3bac99391ab1fa219540f88f7680ab006c7d280251cf60104a558fc8809f006c7d280411f9218248d086611f6601160208fc90c6a00aa012c0411f9201147d98633004a3ddc00d8fa504d609bc7b68f95009e545c88091ec809f3d0402a804980823f2400d8cbd1f490116015802580363e940208fc91f0e00947758609246a1b344669322804b01147e680411f92006c7d286091f0e01247d991931fa23efc3778635025213dc27984b109963b0401292ab0dce17947ec40499f0e013c0248eea809f006c7d280411f9218240278fbf11820492024cf8700823f2400d8fa50c124c9c7e888c100a6116a022c0f71eda00cc0208fc90c6a006c7d28609008a197c46788cd110a1b340c68ec104ea3e1c7ca9235247e3bac96d8f40808b01047e486e31f0d010e0ef8e348083011473d804100863dda022c1e900823ddc024801b1f4a007c02b8045106e1f84437807b039a3d04244807c80af006c7d2801f00823ddc2398fb31f7e122444680571e8101160208f770092006c7d2801f008a220c445913f0fc601ec03c81c7039a045403a8f4109123ecc477852f252101160228fb300d212247a04069808a3ecc0208f7700363e9400f8fbf111a015e7c38ccb1dd501160228f6d00823ddc024801b1f4a007c6bd8d7d1126327c8f28f41057a0d3402b88950fc601dc03d80791e1a071c08a803d027e20b47ea861123de14340c18331067601a403aceeb02363e1a034c06100d2042202bc04100ad011602280418036) (ReplayFast.packedGroup 6 0x8d47cd92fb1ed124d62e880df09ee3f043de874b00361e2c14d852f0ab61ddc3b7877b03023edc7de8f8f1e0a18c438383250e7223d487c88ed046a487c7b490fb1f35047e2a8811e842f2f4c631935b1559047e49c85d113c213c434f89b301be51fc10b8c03185227d42b788bd0fee17449f784f10d3e196c08f8c7511f61abc37d42178ba213c434f89f50ade230c43f88bd0fee4fbc2ad947f0ba213c434f89b30cb62d9c49a8cd90d5e047c37d409da1da02741ee8a6e823f1a7c2e581f50eee27cc0769427259e283410b821f076e0acc15b92fb015612f4264811f25ea01bc39f4217a59e172c2a1821725ba37d439f89ffa5f60ad24fad3fd13d524d6a3f8c31213e24d24f9c5cb043a422c0d781b5076e0f0c84680ca93c3304406f89391366156c0c08fc127de3c143bb876f0ef604247de8f8f064a27fc4f089f308321c5446d89ea93c34fbc2e5908b083227ca4d9c7af101524e62a885d109ee037c49c89758f7a3f0249cc74b10164a6c68c93270eba06047d48f0502121ddc7db88db08ea348473849358b72176487688b905e21fe44f08a57195e2d82491caed0e3e2a2247ec1811e0a3ef47c78f3703960c944fa48f3831231649988a3d15d6273c68289b31599236e7d48fb708e211d47cd80351ce1234e01a91b490cb24d49ad896e8e7f219446984710e7d234e7d584771cdd21967cc8f9d08ea39b2065cc8101960052130c2611272248c0a9897490af3f047828f731e6e1ddc3b7877b1f6e3ef44328f8e90730f6432245ef8f0a0a3c7a3431b8bea17e42fb831b226d037e2a888db0e961e2c1f885d10a5e156406f854320e2006c2788fc11f521dbc3bb863d1f7a3edc383873910ae234ca8b8f9b22524a1c10240df8ab2236c3a5878b0ba214bc06f91c720e2006c2788f731f823cdc1ac87770ef617bc7db8f8f11fa20e491f40df8ab2236c2e88cf901be13c494388f30f5e3f02479c5d10ab213c43a58af91e6e3e6c7d4801b0ede1ddc3bd863d1f7a3edc7c7870708e223ca67cc5c90e9633e42a54d498d0a02942574d3b846e41da692c2b5056e09a491b496787fa22dc461896719ff21fc23542c987120b2246dc8db133933e62be814c999709146df8df086e70c3c1b946998d421a643004c81990200524d0c59b134133261fe8e26994f1dbc3bd83448ecf1d7c3b38344994700648ce48b587820e7c714445d9d32117445a902a993f0ff463ac40729b92ed60638c7493ff32544ff837713e92d9ea6d8a2b1b5a2ed45b34247848e0ad213bc41904ed32561bd837d175132262fa872e990f166c6244c81a2d248ea63ac0d927e530062bf80a897c30a3c5f04715a38e4c9c85e45058a0a1c525f0c3f122992dfe14790a7010a47dc5bf4085873a08dc04293d695df065c5774bc587b2357a114c0c704512dfe063801491b731642a888da92a3167461b48db92a2236c2ad907103e651645bf904301e6286ca7b8b9321d22fba5bfd071166f286ca2c84090b761764461887f1c4e2f024a8c5510ab6236c83894af12a222dc84193311fba2dfc504819128262f7246dc55b11b62bf24d9c9b307fa16e41ec8b0c95f350dc7e048db98b230442a893ef07e2236c06c91e1040a00f457c8a8713e52be683883f1150e2be246dcc1113d62cdc46d49f393e62f1c2dc87d1118621fc5b28bb585e241b45d348dba0e2174446d87bd1a45236e2e58bc109d6283411b839f0cf2236a59fd06d17dd2cde2a8907115f3516457c4b0d86fa206257cc3d907fa254487688c305e221fc6d689e4950f0a3c1584a63812e4b7402c821c941b0f0c8f3916893d7172c20c908b043e06bc6dd49b38b36167457849658d86365a4b0cb0b0f4e2c224afd16907a9253e4d487a7134923be15882b50c2e4d0a46eca2b0f4e289a086cc830b96103c10f81af0be2103c8f383f1021a37d4005817d2a29236e6fe90a6808b01144c548d78b72351c89087d091ab043c77248cf802200240c148c184ae0e44a0a48a199a61bfa32ac65505bd08a606c8014844f089c11485f2908b1d0c68844b787b6167405a868f119e31e42bb84b7114221fc42288c0919f0f6c45c88c3108221fc460c2a9076653c2154c0b50d1e0aa2387c70f248522561c492d28fb3019c3ec4673870a08dc1878cf71bb645548cb86728f3b3204361841b0cf21ebc67c879d0e864e72449c259010a50a2447c67907525002445c419051e0fc41a78055092636ec7128dab211501560cf815f00a9221e3dc93aa862b0c54865488387c207fa437c3e9216d217e249858502be49d21b2c1a50e9a2cf21a7c3f106c9018e031856b0eee13dc1a782828be71f2c2f948558d86106c147933b25a1214e2dd8af8906f1b2c68c482d87fa0fdc5fd482b8f0e444a413c29125cd20961bd8bea9047496c0de435f881a0fa4147835f217120461f393548fe70fa49d647ef82a605545e247ed883207d434f83ed051e335c9688d3f193603746698e091e89048e03981228fd74a1c894890287ff0ffc84b47db851e0fc420c81f519ae34fc8fb8cd305ca3d1408381050fb638223f1cdbb26191f8606f90c68fbf0bdc0c647db8b0245da3ecce09214207023dac3fd1c611d862cf8aa48eab0dec69d471f9bc62394388c11920850c5683f87910e62420c998818906de098c722831501b51bd63dc9374862f)) (q (ReplayFast.packedGroup 6 0x1e944054baf82aa2eba63ac68f18e932261ed8e468a4b16bc2e58525019a380a600c5cb09d6300406680c105764fcc10e4c018b9613ac640849f27e60aec600481587c607ac183881499030fbc0ba820498eb0bbc37449639336258c359899e96fb2cc417682fb16f9315e3598c0e9803422c1e18c011c052c463a287290c01255617e895505ee2c4245ad471116a445a620d1f503fd30c613f82850066025a5ebcf65190a3e2a084c02922ea0422086c00117ae538a084c10d00521ee4084495f99121dfa3fed18312bd0426084802907d20e94217840f021d04262ac87fd005204241f4842f0822174427b811112c63eec77282c71efd2f6e4d28945277e26a23e5c0f101de1f2a191c3232809032e147941d051e42ec12c8d112812032a5ebc68d24092f5619782b0976b15ec8e74b67879205248b44aeda65a0a1252bcddb214d1de6621877917a5283e51e888315a5256e0798b9290af2bfc0798b9482130424086c95b00510426014877b2172043401487b90ab615645b38a5707d21dec21783f507860f049b285510eee1dbc3d285d119560604084941d25ba025c02e84f710ad04260c0947f050e0a1497d90d50e7e2bb45078109066a3bfc5c8c1cd1cbd295e2e884f914ae3dfc8d9918728dd2d9e014877b07d2103c2174b618bea4ab259bd181166e415c36e905e966f1b64371905895f307dc8774abda68a0ad2543c2371b7e429a52bd4871a8a038e07191be942b167450a49e393c603cc4e4410d805204343dc895b886e1ff61d2802885eb16ec3fe8fdc821b41c417a87a5005204341cd8e1722e2446c2e884f5021e04447dd85f11dca0a7c3d3895b173d0bd683885d109ea04342a89459005245c488d811107360fa42ad9365085e103c08782f513c605f4560410da0e204324f9cd4b15f504360148d6b0219278613181b9240d043608680292236174427a8111021e3b947dd829f1726256e079895a8453005411480a891ab16745c5417d8b76176445b908302f90bd646a8afb05ea40144adc6b315fd2356079945d1dde167417a8c4082fb44ac5b6410d80520fa42e5840f1906087c8f38bb5035e54540be803d150e0434014c029133922d61f08a808fe3167c46c44d38cf20ea4a15402980523042025c3fb09a500a6014804b0e2b1eac62c404b8052012c3d285c90f4244b440582e707ea1c54838855111aa1d1445a87f091ab23545808ad315be2b1c51e83d906ee3daa38acd5b0d760b9c1fa880b09ba44b42e487a112b61d14300939d0cde18ac2ac85510e29256e57e88d597822fbc4ad8b9289a70bc44f0404b8052012c4c587ad1349012e014804b046b27cc3d687ab18d9012e3a585d100521e9440588d500364f5429789f5046a043c25884d3009613da4fac7ad18a9235601488d50ba213d44f984d380521e9440593d509a5235601487ab0f5a315c01487ad0ba213d43d2880b27aa0a7c46a49f398521e9c61249e19a623f724adc2f11fba0f64a194885910a3f2a3f8c4dd0fe2180231ec2351dd9134e08782351dc9126e5ed8bd7087a2f52025c46f093a120c247849b1cba3b8c7708ee7009618f400f84d2846b08d4571402980523042491c5c90f411c7e1f68237070a438c913871e90430fdc1fc895a805300a44ce47f185261a5238fc3ed10411c562288625232100a62a880288a771a7c3f844d187fa0fdc57040df87ee2b6a014c7150b3e1c7c57e802901be174426889230fda16cc20c828f07da07d469f8cd719a61fb41728dfb020a1a5c25785cb0cb614ec10f493587f22e52491c4d10e2a0f7401482c91366536c49a89b30592536c491869f0b3e21dc3fc89c1a1ca52c249cc2f11729248e1ee8923126b10a41788b92924721dc3fc8d05186d23ce87e8df08f7f0bf487644d18f7e1c541ee859f11e6312426888b90ff2488c62a82fd0ab643b450e48fd87ee2fc2479c02905920fb40fa8419051e34fc3c2929b1b2e17bc7048107020a344499680411b7641dc8bf861705011346268895d18ad1fa61fb83f916d91efe38a83dd00520b243df94db0ade230c43f842905fa0bc45c847bf8e2a156c3df88b90ff241bc624815514351efe014855b05921c5462483dd23b6062450d951109a21e6e1bd8bec8e730bc465240298ab200a238ac0df15291c463df87e8805300a44ce46ef8b3e1c7a014c5510051047e2cf8a80823b167c54a409d8b3e166c53e402981be047c014855b0ade22e43fc86ef0f3602746058a7b26b62eb204ec56f118621fc45c87f928fe23cc1fe8cd90e720274357811d0e2252c44db8dad14cd047617885d109e21a7ca3f8a3d296241bc055811d056a4bec47e828f215e0edc17290bd0e2a09ac73e86f90e7d23f655e8153138123ce2b788b90ff2085a3cdc55b03023f04782876f0ef63ef47c78325175a3f043bd8f8f0ab60604782876f1f7a0c943bb947f0f362f0c66c86af25851e6e7e0877b1f1e1dbc2ad81811e0a15bc45c87f9116e420c4798f3711fa072c59b89ce8ddf037c2ad81810ba2196c2e4874b0f5e0b9c6bf8fc10f363c3c1db83c309e21bbc378810905660adc7e592fb097a13247d392f5110b11c47da4739a8fe248a11ac0f316ed00a62e880df053614bc27b8fc10f7a1e2c3a5801b126a12c42ad87770ede06047db8fbd1e0a181c31887070e7223d444290f90052) (q (ReplayFast.packedGroup 6 0x420c713d12b17dd1bd637a80288fe71fcc3a9838f275a0ee41b681892662206c3fc8e15995e31cc5904e03a23600a47018aff1c0628f42dc8c7922e222e47588ad29c07446c7018aad0b76167463c88b922e21fe46578bd29c07103470a8e27079216ec63c88b72106380c8958a769c2b16ec2068e15210638ec89583c9051e380c71a4e158b763852721cbd327c214226f1c8b71172420c3fc912b1bc538d63088b2a9c4f16ec71d8e15916e31e2701c38f1c8937f645b88b921061fe48958ba9995e2ea21c1c38326312f560558bd49bdf04cc09a802f01d137b63478aa89bbb0fac9d64d3198e62d7a421cc730176210a456c08b050101fe0798afc805300a49b3807e8be331cc5a7445b8fa222b469742ed87d24d9203fc07f186d04861c793630ea6116a03fcb93024201fc0148d311bba0bb488d810916bd0bb605a82ed0b3a51743fd80ed0be22bf26eecd31223626a2698c1090b3a1e2c2dc8d4b134a517458485cb1a6216742ec88bd0fee0bb405a8ddc82432e4c09080292236316246dc9e51d8504862ce840711f601fc014899d032e1ee408488db2552039c0908db1058e3b326d9c56f11721fe4639893c93cb02d4a4648db8b3a10c6a2e8afc824322f43fb88b90ff236cc6d8812105da2d3a03fc55900fd0b0e2dc8afe82fb3dfc16382c280ff05f4014843121621744563911b081e172c2f8821f035e37bc27781110eee150c15d8fbb11b601fa0bec0290862446c5cf859d086205f42ce85bb0bb222dc014840b071e27947224c2b8e7e01fa218c4311bda00a488d8c59223616742e88d4b1bfa103c2e585f1043e06bc6f784ef18561ddc2a188db057510c66f684310052446c7014e0781a6429a701c56f116e420c2ce8dff1a962fb489c8a269bff16746624deda16200a26bdcded13a110c6014875327de10c488d8d7b1bfb16744f9c9f3161535ee014840b0ea60e3c2ce949103120db44f2c3b926c910c61c7840b0b3a1ee43b890d308620ee41b68189292237da0bec17d13c9331651594f717fd26fe53c94f7137d0b0e07682c31efd1cb64f28cc516c90c2e305847506151a2634484ae84931cb40bd824885870b0c6bd4df7939e37d65698cc5147937c63478ab89bdf13bc7e04ded947e331456a4de394f231cc59646698cd21c026eec12101da49526d9c93718e6254a6d8c0b3016a292a344c68907a92b265ba94f71591328e0e58db090af215c4cf4229a2d208a2339c3f10ce50aa617d82a888d70ff42354b7d8f5a36ca32ec7a90cb925565be811512a90cee19d8ca29183104c460422d882a08b2611c7ab1845061e11a818689a30fec2684db78212313a26ec7af09b90c5e1f383169b5f0a3c41f4dab882636ba672c41319c92f5685c828f081a538c1f48bd48cfb0fec755463b8c7619f2157c2af1bf9347664d8d1c99230fec648486187da37722dfc5bf10c1325e0f98c969b2f0f746cf4cff87f20ff41fd8ac8994b0fe41fe896a91cb53dc5f648d58b3e0f7440c45f3a9ee2f7203ecc73166100a603e80290f4a17cc60887ab11aa27945638b9f07f644b43678b728be700a403e8c110f5631641fc87a5225a286c57e855128b21b3c5f743af96220e7c3bf425586fa0f647f040299726254460883f914360ebc03e85f30b72381c6a585d90e6222dc461908320fe21fc6af8dad1b2e517412a912b04222394215818906ea32945e08cff00522a52652cbed17b62d6c5548bcf25c608dc6524d978b721764461887f1b5a2c245678d9700522aca6cbc5b90bb2230c43f88b9156628dc1f687f906ba488c837837506f6052c56f938f0e562c022f9cc1107f2286c1d7807d1b2e2bfc2dd85d9116e22e446190830ff221fc1088d5f1b5a17cc5568bc316a200a634380289b2f0fe458585bb0bb222dc45c88c321061fe443f912b0422357c2f98aad1a6236b45e983ef0052034c63682f308562ffc1ba830f046e38a455e45f387ba41bc0e5941a8887110c22085f2875f30446cb85bb07f60ebc46a85d9116e230c841887f042206244f288f91b5a2dcc3a78b64875f30dc6088d9707f616ec2ce85d9116e230c841887f1abe1d2c50d88f91b5a0ebc3d784dd225a38541738b2517421aec1e0839f162232aa1d7c5bb0b3a1764461887f07f636b445b908311f208440c485c917de43ac3a786af0bb222dc4238bcf05e619141c983af05a2481a6cbc07d15f936266af8ab88eb706243a741b9848a41da0bac1f3082e1d6c2e490eb0f0a0c3c953817502ca54248b4864f03720dca6bdc1351f76457c7b94c7186f631c240ac2eb13b90c6e145881480fb304403e87ab06363162652c3c31a650c6e652807d986e304418d807d172635ce2ce8cff98b235cc5a7407d80fa2e4a63acb1316e621ee1ed913080fb0c6c6088b4f1abe21ec4d9807d0fa631543578c748637304467f802906364fbc600859d143631645e08bef06fa0f64a89431b805232642c083f101a608149f78c0103ea10748ed8e43136601f40d7803d06362af267fcd7b1726286c54a83f90b3a0f747c18c59178216e416485d917de230c1bd8cfe9af72e4c50d8a9513660fe42ce83dd1f0635ec6bec87d10e215ba6bdc3f9084e10a41bd82f317da0b245df4d5f87f2357a6b9c3db05d643b26afc2eb258134c65a68d4b16a134863e888ad244533e6179906c994b) (ReplayFast.packedGroup 6 0x36842dc859d0ba622dc83f8b4300e20bb42c9898114ee45c412945938b3a13e65fe8d4b16e511866a58bce84d3352c4b4425384a62e9a11cc2b7056a0f24148823925ce0db2038c3e908c216e42ce80290ba2313c48f85d711721fe413480e71286236c4f28eb90eee3aec3dc84f9091e12742418eb51cb23adc0388cbc84d300a4627859d0b72175c45b907f1686247c56f8029189e09a42ce891f0b3a2c246a58ac7071e42e2134c3e90b3a16e42eb88b720fe2d0c48f93ad15bd04f609e8c5883b7174c45b907f145104f6608826907d616e4651859d005218444df859318f2352c45b88bb20fe202409e8b4316da118c72591650af606241ba909b24f904f62ce8d4b07d62e3c2318e4b22ca15ec93e81db00ce04f46668bea8b27164c4dfc59d0fb231546a58b928fb3040c67246118b72167401486710b2631e46a588b7210641fc308891f168635ac55f46118b3a352c2dc80291ad62dc48958ac48b2716745f6840318ca0eae39b8850870708dc5438c27068d0d7e6628b0a84d30e0c1d5826918262a5c2ce85b70bae22e43fc8caf0c222d7c20783e9085e0e6c5e1426987560e0c6518c110b6e167401485d10bae22dc83f8b4306be2fb42c981031c9609a48e9872301d2369c6f745938b3a16dc2eb88b720fe351c5a18b6c86bf164c54a859d0b6e175c45c87f903ea1f642318e4b20f216241af8e148fb316742db85d70c2222dc83f8d4705da2c4a2c9ca930b3a16dc2eb88b90ff231cc1768b4c875700a4628838303ea328c2ce80290b720eac60e8a7f0c2217646a58b3511722dec3fc84190206118c725828f195e162416f87d917610eae1c18ca3005216e42ce8c4d18f2352c45c87f9171e09a45a58c73152109a608183e9217245f42c9890711d2331c1348cd4870700a44f08bfb185253441c18b0b0b3a175c45c87f91c9a210c4df8de31bfa0eac5648bd503fd0e0ea68838320f235ea1c1c59d0bae22e43fc8843155a16746578bd307062e7a5fdd4d10b3a30845538b0718f222dc45c90830ff244ac6578bfb20f22f324f0c0290b3a27846d0802929a216742e988b720fe2d0c48f8adf20f237d26d0c029189d34ae10e84590259339620a908b043615ec2448491035a374c464812d0062081a651d0b1182128a65a18bd893c3303448f8ae293af34fc669494f952e22dc83f8923968629da48fc4091c9921b62db8c50908710147264807a1d20f4c40341b18ea6104c0f983ef071233941878745112a278439e86010362453c9378fdb002a0d0c14a833a8f370f742cf85bb07f6175c40c8ca3066906de1fd83db0ea900a60148c368243275c48f93e3136900a60db87a502421e6c0148843101621b43d687a7141521b651487ab140d210e0db879b0052446c46e40298ba204840db879b00521c363d2880b030d00a63cd85d1005204842e5846309ea06dc6b5911b0b96118c4a781090e1a02d435487a50832039c76b868f10260e941cb8bfd1da20de45e7479b805206dc3d289230f36316216dc37b05b51e6e0db879b1d311f5673d8b5e8f3706dc014879b0f4a248c62c479b9dc604840db87a525522a542dc859d198506de0db8a1a87671a3c17c83b2836f06dc090911b10da210c6088ee1253603b49f7899d016a0bdc25b879b0fa921b60db89b3024115de17e906c836f31640db85770b3a1f7c77141b78aee210c0908029021206dc4d48d2b0b3a16e42ec88c310fe11ac1bd8980836f0424695859d036e267c2dc8e230bb21cc4461887f08d60dd49e84813836e36822bbcec11086042401485d10d5215dc7718d6b0f7a309434784f520c115de760884302121aa42ce80e71dba3b8c05a8ded27c631cc2bb85b9102621b46364ded816a37b475e4ee390863b860848b4e9dbb255c76e85b913513b76308893c9d8304847608cf518213b5611e82869d83210c08480e71d8216740148c110f72112c7708ed511723b742ec4ed58ff231cc537893d14ee0de405a83a51da93b86014884318b2112c084859d0b72176445c87f91c2a294276ec5b918b13b362dc8c129d834fbc09041e9871607a2421c1210b96118c01443b387b651541d988429d6309ac0964eab87ba259a090c12114353a663d58c109cf71eac59c46c18d824bc2386c70d16bd2cf612b82829283104c8b048db91b63b0c49580bb128104860148b3d0f4a4f5459e81211c7519a636086689cbf0fc406990af1cbe1a8a736c23715a5397e1f8828f01a650ba699c28f1a65397656f837b29424d6259ecb3d15f9389e07e810100290aae20981f307e20a3c06982ab21b52cf6090802918222cf42dd8e5d116e420c2dd8e26967b16ec3a98b3d1cbb1f44729c55118912cf645b90830bba062459e4e4795d61eac5854e3b8e2a3042701ccb71489369e096809309dd201e1c488608deb290c65b8a6c8d9f0f6c5164121805235ac014911b1c061b3c4b0911b02422ab43d38aa8824316ec20687a5072e446c090880517a504862dd87a5072e1e9c5e78509101a420c895933102422ff2367cafd0052380c3d2911b0d9e2ab42dd840d072e446c5e98509101a420c8958bff0ea60e3c9d683b91b4d1b3e01484090dea1b3a3f9c5bb100d1b3e206859d0fe61b3c53b47f38b3a1d4c1c793ad07720db40c487d68deb16ec014840d1c061e941cb859d0fe61bd470a880d1c6b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x536c2c5837b09a1162e5968d5f16e913462db881907b62d7a1afc35f192a167462885b711fa20621d6c5b710310d7e1ed83d9164509a62ce826913520fc4069835f23c23264102857b02ca0aec6954269875a325413443ad87ea0fdca6d84d113060a3c08180d305be3ac469942698b3a319c2db881907b22f4a11cc1b300f601c42ce802904d208e462885b70bae22dc84194cf13522c2c08184630912392c2bd8587035a08c48bb42398472167462885b70bae230c43f835d973e357c5af4269805201c403d81b30472167462885b70bae22dc461908310fe533c134835d12d6251c4bd895906fa10ac17c8025134d0d761ae87d916150d765ca826987f2357c6d68b22847316741f88c510b6e175c45c88a304d208e467989a305530c3c1c2823706824a64655414d81a60fc48f0814d040a12242c0816522d233da134cc510b3a16dc2eb88b72106533c13489a90556040c585426998a216742db85d7118621fc5e189351b5908e60698385046e429c6ed82911bca020c12e9390836701ec03881b30ade22e43fc8d05152d06ce03d8aad00f601c401481b318a216742db85d711721fe403d8d308367167411c81b318ce16dc2eb88b71186420c42d887f299e0aa4134893f147e297453c828f0832040c1bd83f7032a0b7c9ac824d276109a61ee88fd0bae230c43f8268855316dc2eb88c310fe22dc42d83f905520eb41ee8a7906f60654836835b05e609347098aaa8553175c461887f07f209a6213825386f62ffa0d9cc95036616dc2eb88b90ff2094c1fb8ba914f1094e2eb88c310fe36b440c83dd14e106ce41681b2847308e4628859d0b6e175c45b9083299e094c58581f521d22e7a129c30f07f22ab42eb88b90ff20fb41ee906f1032052c1ba93968473314454b859d0b6e390a0d9cbcd1f062a9a03dc0710b3a00a41548239189e388c3ef873700f606cc592802900e20aa411c807b036616743ef8d730b3a094c71141b38b3a313c711873717de313c2ce85bf04d20c3c0f98e230e620e248748e29158e0c3c8cb83ef03e610542918e2b221a06b40d991691056097c3004269832e230c43f82f108560dd41878cab0ede3e2203dc071047201ec0cb88b90ff234142ce87df149501ee0388239032e22e43fc8d050052313c2ce8e230e6e29cc0388239032e22e43fc8d050b3a0aa403d8e230e6209a203dc19711721fe4682859d022a352c1788aa900f61c7a11cc2a900e2167411c8da112ba0d7427c859d12ba230c43f8e230e62254c6af8dab12d10d76038859d1b422574461887f07fa23ec3578e230e6e247c11c82a906ba162c3518d5f15be31d46c284190206118c9f8857b22ed1a8e2ce86879c461cdc592458b855201c411c8da106ba16744ae88c310fe388c398891f0b16357c1ed846b06ea36ac1878ac7259a1fea2c5c239169d0d762ce895d11721fe4711873706ba2c946398a7687070f241dd834486bb16744ae88c310fe22e43fc8e230e622d3c6af8c7304d336ac52d42538e6236ac589423980e216740148253047209a46278e230e6e2602134c3fd0b3a09a448f8e2311f61cdc3578bed1a962b7c6de8b7284d30ff42ce8bf918ca53dc6a588fb160a2e6c3578dbc847301c412982a90b3a08e41ae81f3134a43a4134435d8b3a209211cc2a9061e01c412983ed0b3a00a4627891f1c461cc411c80d3071238a48cb8abd07da0c7400c8e6d19ee209c29142398b3a2574461887f11721fe41fe88fb0d5e247c18783ed04720d741ba8237281e0d046e58a5a8473257445c87f9116e41fc7118731123e0c3c1f68d4715522c241ee81ff03ea10541c48e29015638ac351823884a70aa4038859d0052162c71187370ef22604343859d12ba22e43fc8e230e6e29dc129839f07061cac5fb47798ef22672412c95d11720c3c3fc83ed127a0e24837823723751de634387788ff7148c0d682bb19c90d761ae8a5b1b7a28f23bcc30f0b3a257445c87f907da0e2411b834102963fb454a458b9332162c2ce87790f7321f4438895c8ef31a1c412835d1549162e2ce86870b1622e44ae458b8ff20c3c1f68237070a0d040a5906f15490ec61ba824e855301c42ce895d118621fc6648bc080570c3c1c292cd25ce2d1a012c39304ae0094015883f0b164e0a038c071182104f65f0802b1b5d01c609e807105520ec42078e3c876319c46ff8b0a855300a41548aad189e227445c87f91a610aa64d4859d1b6e16dc2ea88b90ff20aa454b91f302aa0e6c631872b07050aa645c87f90ef22ab2057c517076202ba038c13d055201c2308c3eb0f724d8c4bf44f9916e41fc5a1898085db1cdc9cc42a9855235ac67a8b930b3a352c62a42a985da26740148c4f0b3a16e42eb88b720fe2d0c48f83eb03e62b7c20584f91612352c1c78ac705520c3c39e914f271e4cf41a1833b052a5254131836b0b2708fc66f42a98b3a175c45c884115722b4c05a82fb07be1fec15480ed051220fa27cc59d0052313c48f85b90bae22dc83f8b431bba2b7a176d17505da00a4627859d0b72175c45b907f168633d433884f885db00a4627859d0b72175c45b907f1686247c3388ade84a7228c3fc859d09fa05540fd883d0966145a038c13d1b4201c41298a950b3a16e42eb88b720fe2d0c45c87f9016638548f993e303f6052c59585c116a9094e6d9895680e3) (ReplayFast.packedGroup 6 0xfe47f046bf989e16742df8afc8ce700ac38a807a8cc300ac03d87a500521c543308e3f189e45443538673152a2e4c5a787e918e22fba339ca950b6e16742ea880511721fe47f694b1029602ac5e08729048a0fb44794661989e198454a8b4f15fa31cc3a094ce8cc32a542db859d0b7e175440288b915a61fe47f6922302961fbc58046318f4a511a303c8b90ba916560a9929e8aef31543d38c5880fb01f453d44d181e6267225bc507182112460ca819315ad12163a68e1b1b1e0e2435d86bf0b2a15b216dcbad0fea2dda155c489092203ec5c2848521ba0ee40668dd325ce4df2106c263232904f60ab8bf680f700ac020d367182100ae2ce8029107a00a401584d1008201ec09e8c4f0b9a083423182ab05b615dc1ed82f9226212dc4c04577965615dc4a942db96b62fb416d89a48557167441c88bd0fa61d3468c86af18aa20944a982fd16fa36ac374837d1b0d08361068c751abe2d6c67c8b2a841b1d3468c86af029a2e744128b12829b357c5a7413d805200ac268804100f616740a68839116e22f484187d3299e2bec72e813d157237c43a682f90dd20e4c357824e829b01ec6328b59196e2c1203dc59d107a1ebc03d9151113231d41fc8d5f1b5a2cac88f8b2080f7167441e859d00f620e445b9083299e2bf209ecab91abe2b1a03dc07b0d862d6470d83db22622fe203dcb591abe2e6a020c59d005220f4014802b09a201ec020820d0b3a313c2db85d7117620240a682ab027a181c318899d05fa3152318c3f103e617bc147841d0f0a41b45d38e0917c236ec19f460786fa2f142158bed05fa2602155c607173a25a417e8b7d20da0df45b982ab16c9181e1fc8dad17820aac59f82f305e22692155c7850ce505361f891db01a6094c0c48205029a052c0e9837d178108362ce88990f5e20bc8a88731189e16dc2eb88b71186216c43f820d0ff62dca106c3f917de0dec330404180f613440158029105a083402084d100561e2c2e884f51f821dec3bb876f0eca3e3c7db8fbd00360df41bd86070e0e18c439d88f511da1c6a106c87d10e208342db8c78841b214c63c404187e207cc2ce8c4f0b6e175c45b9083299e0aac56385ef1cbe34cc3628d41041a040407e804115a61a8e5e28ade855716742db85d7116e420ca6788b911460fe46d686a315be33e4584420d8f0a105c3a682ab02021e8c2bd820c905b01ec268802b0b3a00a43ce8c4f0b6e175c45b9083299e2b1c2db85d7116e420ca6788c310fe1ebc1fc882d037e3d0c420c19515bd20f643e8871189e20e62db85d6905b16dc2eb88b9114636b4351c6a315a520ae17c91a4904f25544a6425387e2034c129420d851e0fc40698d3301fa083401e8af900291a8e1f883850d45209634782f919391fee1bd83f70cc30654859913080f701ec54a435b85e6293a03dc07b0052313c44e835b1171190612b863886b71fe42f8433f883a195432441fb883a07d43c2828f1c12040c85086490c820b7a03dc4d100561e142ce8029189e16dc2eb88b7117222ec841885b0ff22024a67866103f60fb403d828f0ff60cfc67b8305104a29dc1bd83f7032a0d6c0ea824d073e01bc9c84825851e1cb23fdc28f147a1cb6a5880ab214d01ee54a859d0b6e175c45c88a30ff222dc1ee807b20de052c62a86450fde2e620fdc59d0b6e175c45b9083299e22e43fc8df703f620943968a951a0a32bc4bc81031b5d1cb63968a5b107229ba396c3dd0c8a1cb2330c59d005200ac2688c4f0b6e175c3d787fb22a2209435387290d3a19bc3158ce1048a1ebc330852926b92096461887f104a29dc5e28a6e904b230c43f88b90ff20f746579131174d1fee2ce85b70bae22dc84194cf1172228c3fc8a3d00f641bc6578b0102962b4c3f7c72b0ca11f6e11c88548fb31ebc44c8d2c87ff06541ff4779821e3882351c237061e0aa41a08179160118be31785ee89a31344608424184823442268c02b06bf1ecc486435d8fde29ac0ab8a9884a7476c94d91d3257a081211cc7850836382414783ed0f824dfc07e91cd27262924a3241fb979e142455441b390862baa057c0ed1b5d01ee0f584fd243a07ec0aa80ae80e31ecc9b1402b80e201ec11c856f118621fc1af802b04a610ac17b8b5e80570d7c03882390052313c2b788c310fe16742df81b303e601ec1ae841309a20c3c1f7873d16161a8c1ba802b052a250400c914f06851c7e14a894089a30d741af8071047200a4627856f118621fc2ce85bf00f6134438f837d1646009417b84b717a11c7e038807b047200a4627859d0b7e15bc461887f06be13441ae86a396fa10ac17b802516b9134655d84d115a90d761af80710ade230c43f807b06b913461be82f708550d7e03882390052313c2ce85bf036601ec268835f0d462c2c12987db16fa31b2351c56f118621fc5e9858b978a2fc21afc56f118621fc129835e89a301c40148c4f0b3a16fc0d9807b09a204f457f44d183660fc40148c4f0ade22e4451859d00f6134467982a918c51346038807b09a20df45e144d180e201ec11c856f118621fc1afc939085509a667f8dac847306cc03d80710b3a00a411c826906be31442db85d7116e22ec4619083101221fca6784d10b161a8c4ac887b13051a8e20c81030436422c0c4857b19b6052c12981d28b172aec43d8ae089a316dc2eb88c310fe)) (q (ReplayFast.packedGroup 6 0x1ee46af484990922a52444c9d91caa2842424cb4f143621246af887d10e222741fc82eb1bae05546288551189521266af887d10e238e241bd2cf23091f8678785131f4d1ed62998fb48e331f845a743518e6e2d0c4558cb08513476c0cf929b0eba17343c281f50b62158c38c80a50b2e142c2fc85fd0bfe1d0c35388368413167c3d587b4834f294c5a18a4481b308241448bc1034e36dc1d080d9133a1c842db835114b62dcc309c3f703550d462db83f9152a06ae3d6859f07ba377a0d3c7ad0da6107c413861306a206ac4b48b1314b6069c9f141ab8f5a1b4c20f88270c260d440d581a7834e1a1e2db8c4e86a30e8434341ab8f5a51c408e8644834f0e840d581a70e960d445f746138da6107c41387ad0ba2184a423caad16be4fb44d4420984122e4a390c3ed074207d420a830f0f9238a47158cde84132f0442389a5108e0a2410483a101b21c8420f804529ca36dc1fc89a910a21cc439b87c91301211e1448209108e31543908714908f0a2410483a101b2211c6db47218b9a0e84353872925ae332a06cc16d2776336c06c80c70af6389410e872103cd211e17885b707f20b564318a94841326745e082f107f20a2420f85d10742082442388490f4a26240758dc517fa2d6c35783db05164a6c6ac8d551ef23dc407682d490930e8417888490d0f3e2494d876f0d0d212642394710e7221dc3fc8b4d27da2a4a423c3a105e20fe435388970e521abc94d80ed0d0e2d3c8cf88490ff21f869f68a948d0f4b1452a93ba8ca351c4a3f8c688413082414446138f7a3e22104cc590ab6313c309865107de082484c94590af6424c34387ab0b720bc41fc83db18d119463d585b905e20fe4a38948318d1184e3d583a1258a51c439c887510fa41fc4388b430c4e390439887c90c26158c59346138e7221dc3fc93ed258a2a52144c289143505e639581790ca110ae1ed89de855308dc3094289978226741548b930da61f84144866116fa0dec5f742898fc217341fc82fd0f5a07d444483ef0ade22dc461884710fe53c4836842b16560dd4953874d11da1abc14448898f5a51c46be87388fc31744369841f0f7a0bf43d68f888553286c4ce87e105523152431c59f23710aa615487ab26ee3162154cbc10592313c5c988891172230c451887f0e72357c1eb83dd10c62d3c2cd82a89113390444e8863989233cc54a47e1933a31545c987e10fb21c5229ac37b032a14d4457887f10c622223f0c02b17820bc42b788c310fe41b439c8d5f07ba2cac11b87e114ed26b65f1856117ed269e273869f2499268e1fd8cd08eaf095c20983930e9a1d5ca2593d1049e4ebc68880fd0202051433a801501160a124c4c7a522a2061a0ddc1f50f0a1074075882f253606ec8ed40e9826a04b427380e892d7139c06a8132892b02440d281e702be05ac24a483b8d3620ea4acc4e7072619e49268b2f0efd25563d786c30e01254e27380d527b125367358f911f1611dc9874943882e1d341ca81a183424f7a292c3810a4920ee26b9111089a0f922bec3b925050a661dc814883770a640dd4291826e04cc041811284870ad415b824307860a44712821f0436161407f817116cd0b46712857d0af6087c10e83c101fe0aec6da81488093420c168804923aa09740768dd9247600523e3c83b0f8d0da61dc83689273321426b493589c251ea48bc09309c204c2489cdd911b5108e46d8d7907210a9e1458d5f1d8e0a9a196c37d065a108a47ec3c906263dd247ac0910cf24fea24fc0d30576127c0d18228918b0fc41a780d3040a236c0af8e2690cf05ac103400790ce001a306c3fd118905860b081e685a30f24306423b8cea08ec143428985120b4493348f39c96040c0cf81a32726236a476c417284923062b584ee84830e543a694510122512c12b898904fa230412780fd0482005246dc091025905c60b0817100290e461c89382873b08dc1ce8a5690f74e3465b485584860052186c30d000d205642a8815140d215617982ef13a920f63d79280905b104c12b839319be5052132c3ed04c9042e0859500817702ec232482587de336c0b28dd304151fee1fc8377060e366c374427185d60ddc18382708feb1fd436f942c8feb3e143738fc48fd302d476145a58b4a52c23e9c2f905fa245a05dcdf901751e9e4d88a0302ba27a205dc64d238e0b8a05ac0bb016a02cc4d640bb922602ec48b47a380ce0a0a3b3ca2b144e1ea45044741944628ac72789fc8e77066400e471b8cde0e7c11f91668b2b165465746138b9a10748ed91e72209094e1f78785083a173412991db23ce4a6c39191d31b26519c6f2829901d61d9c68c40f78c2603da35fc19503262b62244d1db09124a6c0d68dd319020aea339c67314ca055c545467382a605545db44858f5e1212330c74d1a3218e4327830f03ea105c3c2950880f716e4201873700f615c442842ed8e8234ba03dcb43032a0bb2015cc3700f619844fa802a88470df41ec8422866f0bac19b4661805601ec01486610ce61afc3d2882f0e6238fc2ce91510e76313c2db85d5118621fc5c985d10e351e2e1bd86e88e7737142ce8253189e16dc2ea88b710b61cec5b983f7032a425c7098b648e7716742db85d5118621fc45b885b07f226745f782f106f6065444446bf80521afc03d471b969e1ba41be837b178212145f746e987b6) (q (ReplayFast.packedGroup 6 0xbcc2dec863147906ce215811f036510ae838802a85df01dc5c980cd143610ac1778571080a064c2de87ad155216fe2cf85be8b7b15c408f87d685df0bbc2cf8a03023e29443e48405293e533a177c84305dd10ae2de842b0f9e33cc11a8604885710ac27dc4fb141110ae40a85bd080a28242158cf3144110ae2db859b085631a23e7c5bd080a00ac679860504be30443d6877191f22fb212fc7a507de07cc31c92a71cf2097c9094605880a224484188b710ea210c72094a31abe2d522dec57105de33cc4ea457196121eb457542ef85de20e4461887f28b62baa21ccc170b7a306a1ccc9f91c9e285a176c14b080a16dc2978843032615c4705843906ea1cc497194cd221901de627855b00ed0a7e45c87f9116e420c1f1839903f9090ea2e893680ef01dc0148a0d053e4ea452086050f4a1dc43e787a50052090c2a88a1b152a31245f78b4f05da3faa31fcc630c7e2ab2302c077141a00a414f93a922361544a3f8a1b0b76175c45b94f717de181462c4a419726290488d857694af16eca3f85d711721fe4a7b8bf7165634bc53b4a41a23600a49d48c5518b2290454a429f80ee2e4c06690b1223615dc88d8551190e1014a2e88b1053e215c4b18c2e92c3258446bcb091616235c580425384a62bfa290c9451572148451e46ff8dfe1c04333869a9483167c6a146b38b3e352a1d7cb091a862c2a129c6b315f501de03b8c4e82eb00ac509407782ea313c03b825318221eac3d283af18b128e657687009453277c3cd8a5084a701dc1298551182228345c98c870299094e2a882531b6d05362dd85d7118621fc0a6424387da090c6db4a198b76175c461887f1abe10145258d9716a10ebe3a2874b09ba356c35d86010cde0eba508c3c3076e4da46db4a0d819a2bf2503c69b2499094e273855904a5280e2cf8a3c8d9f31a443186ce93d3167c2cd8a3880ef01dc4f2c9e118a923e62dd8a2706f6064447c8e0b2106052c43a8d8b0dd22d6a4f0c7ad1821272e01589ca80ef313c03b8c548e37166c62f429f853e266a03bcb93019a304403b81758ab600a203bc55b15fa01dc729859b1a86316203bc55105e627842dd80770e362a5203bc3ed0b760bcc6c58175143601dc5f749e1990e2d3c4ecc3db234927562cd8b0088b72ce45048c1908b62a024dfc0d7056926de0158a0485df0bbc17982eb156d0bbe57482ef156116961ed8dd081730f742cf83fb0b7631e445b88b91186410c84187f910fe177467785a5084e01340cc837f013202e4003439982960e620d4c16d03524eea388d4930e9d056e2cf83fb0b7622dc45c90830ff2056a05ec7110179056e2ee821320de52c40ad815100390e661cc8211031213124acc5c9107910d61e08434890b1ebc89684848093102402448e7833653d23fec3db05f2166c8d2449f94820be452c434f8a66006a044d1db253603ec7128089033e173420e91e709ce376409b42ab89ce127a102c2ab0702059c10d918b025d05060fa834f07e2015484991e725ae28343fe820507aa34640a085f90d4e483a058c0b301622c62444d3e3164121268c688cf231111862308bc28e1b549414240cd819a2f02368d2cf2a0111fe23f91b124f51a1e13f8023289108fe11f94848bd7137c2f545b38b6645aa164c2ef05911986a3f85d28ca3166c6798c188c9700a4288c5b124fa1444105463f9a5e2d7a29acb4313ed03360668c11081e41ea294d3ef1819148631f93ec893f03543a88529006204da244c3f303750eb62908c99069e057c2bf849e8663139c06b93d8859316e4359868f11cd0aa601589ec819b03345e0425381ae1a7ca56910a819b03345c940d98b722a5a066c0d9019a094c8ed929b01f638940448de91b8a0e84459908884a71b4412982c9005219841f6839f05510b2612986d120e22a5433080d7083a0b2419887a501d620bc6ce864b0d32438a198c3f90662289c51182f30b6e218a198c3dd0b3e0fe419882f30d0d0cc65fe8c6506f60eb2164c6610aa2286c2e8841f0e1a0fe416482f31bae055462442c997fa0cc462f42538da20b240148253091200ac27dc7ad144d12260158889136d094e2448252859317341fc841f03ea174403c947105921e943d6870d131203ac4178a2717fa31943e48aa90e620dec0ca85b70a6a544427d8c5f0b5a497a164c079059221241fc835b154a16dc3288487152921261648c0115290d6e175835a85930b243e486878d0e0fe443147c985d60bcc5ad42c98aa20b241fc8bef18920cc450d471b9892348450d46d1a6ee1a9c3d7871b105d0e762db8a1885a306b494742939a8e2fb45a18aa2819b036420f82d1019a1e943d58235052617b4457429387da090e34f84e726d2543438182930cce1b42066c2d101b2212462c8243019a2a5406694830ab61f2448587f920de52c40a580ab07391f2631387310f91090e20f85d104861ef462c811111db3f4c3598c548487035c1f6869f048522be0158a2a9093212462c48ab82d2329a424c0d910922a5403c889690930b4406c8849112f00ac50d48498b720f7432e80d718aa1a7c871471589ce514a168c71505a11ee63d2837b12b22ffa168c0d90f722124066d0992776033406082d090932d3c62c82eb07f22a542dc88628f93313c5a183a10f922fba3dcc0d910920fbc67987c50056276401594591456) (ReplayFast.packedGroup 6 0x8fc866937b08f90cee2e6878508321cac08182490aa216b40fa833b002a22ac28181690776507c2b0852d219a130c270813086774dec6c2823f1a221e5c8b7431188321cac081824905a215448b887bd06760f2418885bf05be088c12c8587002a3764054433b88321cac081824905a2154419d8169068e0d141dd82df05ca09b4334433b82060cec9bd842a867710640fa873d068a0d0c19d8295002a020c31942d182060c3c16892fd085710ac00a42498b5a113c0bd82490faa198c29685011ee9199633288968cd34a943bf466584b60e7c2e880030cca16b418e81b30cd20ee41dd86770f7a3f8c8178dd50a0605a425590cd200e1802334c31d0366000c2e886650cee1ef43348fe28cef158429e4669862222aa332c72b089e05ec970856109ee1992331c44f02f64b8499546339b0a039c364449d8e521272304c02b0ced17ae2ec88b720fe1e3c45745778d2e252229dc3bb07920d143ea829507a21064142853b04b2510c00a40038006225a270c41905be20fc324826b08b20d1a24ec5771a2203aa19ec7b31021096e18e81b3083241ea073c25b0cd60a1200fc029189e16dc01580e680070c740d985d1003e000c08181af8cf20e7c3f781af004615b216cc7290e4a4ac46698da480470e7c33c87ef09ce245c04980c519d60a14011825927fe0054270924d0dfa1d9418c8cd280471c943b785ea8007000c18e81b3003e174419e856d073e19e420c85cb0e8a27ac84580230f720b7416c825b16221a6c345433d803e000c1cf8679050e0a1497d91c7011f1cfc61640878e4a0cf43c54003863a06cc00f8003010e360c047423d8eb21f8ca4a408f863a06cc00f8003011e021c26f846f0cf21b4c25889eb047a19a47e5846d0cc6125c7da88cd1f4e18cc89f90c3247908f600f831d0366000c047808709be19e401287ed0916125c3b2876f047a466c6dd84d706321bb49fc869a847b27ac1cf841904361c2424e4003873e19e420c81f5274233ac304828704b2006411e800307de14ec9868d93292a1c946ba40038cf2137c2ac839f27424ffc143823d04b21824675846f004a0af433d8a391cfa3f2c7da8ef11dda18cc001467b8fda1d943b7849d1b760b7418c869b0df9127620c821b21161c8c3d581c101c20eec18c8f751c65120e4be891d00f6264a170c73d229d007e170831d0366174400f81031b2224d42b6401f896214f4237867b1f963f04247849d09063e9c73e801f1f6914f62e884f71f8106d63b98346835f040c20c925d036a06bc29e842b9bb210aa3f7c08b1da91fa617182df0c864ac23eac3c907764cf2170c39f0faa22cc3ea831d036615dc94d81050b9a088464b91db08321c243f487b91fc6423c6c98347068a09ac1dd82e10f2e0c6468847e9863a06cc94d875f850a0b7445f45778e521c943af85768fab0c740d985d122e21ef23e7c1cb17211c261cf90cd19d600c489744e189c219ec0498709122d14d629a8a0a8f7308f48ad47ab8b7e11f41a2478b866635d2073c0e70fd204823b8c41903ea0a3c66b83ed13ae36f22f5c4df0cd21a6c2f588a08cef039c09080b51d7119b61e4823f256119561f1859f03f90e161c29382867f0f24187833e899704d4265812c8c13096c33682848b7f0f2432a45779a22346229dc107020a10640fa8287050a0b6411e94648a33040c20c81f5051e0fb46de80d71a7e0142275c28f07da2922215c29524750ebe20c84eb1c0236ec986853c836706cc50d42ed93c62482149c59f137906ce0d9829326ae0c5c2bb429380ee06cc5c980cd075e210c2cd829308160bb42e08c48852710144218891103e243c2cd859f062e10d4149842b14ee01ec55642938a5e33cc1498aac886b318c7278bf6875f06cc0668b9307ce10d49d680710a322d8c50183ae8a33235c038c3e700e110d60d980cd00ee0c5c177442b87360f9c21a928a85df2b7c03d8b0a803f1824a8b801f25ed06ce0d98a1a855b27dc7278a0a836706cc03b8b93019a00ac1778c11055a1cac29d80cd172601dc0d982ef18220ab40158cf30e561eac1fc842b1122206c84187f910ea14643ea88470f721ba228cc07717260fe4448908310ea174424285bf0a3110ae2e8852f1c8e12140df8adf032a0dec1cf8f30855b1eac1fc802b0f4a14bc2e8842b1122206c84187f910ea0ab433b869f18d615b233bc63f090a14649118bf70f162d5228cca510f1629da156c3f908561eac01587a524a6052c707837b0ba214642cd82ac8a33318c2428bf6855b224440e88091036228c156442b805617447238b01090a2b7c0ca837b085629d451e442ba4a641c40a58ab903a6368c37442ad855a1cc429785d1279a14641ba87170efe19dc2b642ef85de0fe421588910ca3420c45b856e88570bbc015865119e6280c41c88b911861fe443f842b0d3e270451e465185de00ac4ea88391172230c3fc887f085641c45809223147910ae6c482ef95c6210c328811e84bf06fc2488f42836701dc5c980cd05de06cc27d8a0104be10ac51346058cf60a1a215c3f90b6e0bcc43189bc84bf280427d8cf3139e289c510859b1922350c0c4819b14561d3c4fe41b3805606cc2b884051122206c3fc8c110f5a097c554906f2446052c3f78c5e84bf1eb42b88405046a097c3b841b3836610ac302879b152918162db8b0907f2)))) (q (q (ReplayFast.packedGroup 6 0x27846128c6518be0fec7078193244a0dec3988dab17d9038602280c50f4a0fbc18e93b5036501c63d283ef26aa15c2022ca1b02460314038925302ca33cc08b8e0107de07cc022812101c22392022c31d0366104c18783890e7a453c0228343052a005413185931a9d038609094f717ba03845fb4123818a01c46798117063a06cc0d885bb024630945fe81b716b5048e09094f717ba2cac17c89d8824316ec2cd94a316aa06dc5fb40719436045c0628121189e048c038871b16c62fb43288fea80e3247ca7b8c6d00e22fb2091c0c50242313c9d4811702d2143468a8b63015615bc45b88bd21061fdc7f589ad1656260417d812282d3064c18e81b302ea166c2b788b721063fac998816900e2318a0bac193063a06cc20683ef03e6000c48f883929ee22dc4548169061e01c439e8c63229e32c4349869082d30cf45ff4121818a045c18e81b30aa206c464394f717dd031618e81b3018a1e9440889e4818b031451380c5024205a4554879b184905a60018afa818b286c0bd8169024205d40d78a81154a031452841af863a06cc090859f0f3630a4a7b864117b905d62048175035e2a040628aa4835f167c3cd891f183d05ee090816900060c740d98b05147a2ae457585b705f2218c1fe83f71616190456f4169822e16ec0b4817b145251c43cd83fb0eaa32dc5568a7710ea38643a7417b8242154422d4169822e16ec090831d036610240b48a8114a251c43aa8cb714ee21d4209830f1b5105a608b81210f363042090c3171436045c090816916be10240bacb5914a2167c72641698242045c0b4817b155a319c2cf883929ee22e45ff87f902ea17020bdcaad18ce3d8c31f41698242045c18e81b30f2a05a42cf876100f629da0b4c40902d105d60a5865482d339346274121822e0c740d981210aa2295a090c7531b55045e0018afc81fb00ac014839902e903a61568a0481c30fec2dd859b0fa2393446182bf16510316a679085196d02a614a80fd095a031405440c3820223f205dcaa519de29da028c5b710a5007e2ed86c880070c740d98003003e45c402888990fda02d2028c01f00060c740d980c30a3210648b882350f0a38240fa828f07da34fc24e90e90212014405d8fe281870c740d99171004a000a028c41903ea0a3c1f68d3f22e21e9411a87850b9a03ac86f8e090d42091433a850b0c56133c15c401f80060c740d9801f0056014444c844b004501463d28419072e13ea00fc003063a06cc00f8899089638ea00fc01f0b5a000c3d2872b063a06cc20c85d1072e08d44c480eb1b3a344405d844d253636ec2819488803f000c18e81b322e2007c0288899016b00ac0114051a2e2009601584fa803f0c740d9801f0206000c2e881af00490116187894100320d0a012d171174a08d200fc0030f4a0c740d98025063a06cc00f81071b06000c12d8e3b0fb2000c3d2831d0366106411a91db01d61b143638d9d0c0219d438440258cae009200fc0030f4a0c740d98419072e007c012c02b238213ec44c88ae8047470450e401f873e000c18e81b30832174400f83af1c02008c012823d0cf209649a38284804b1ca43928cd305ca1b0495840238f4a10641cb929b0469007e00187a5063a06cc20c83972536086c8458235008a172c01291d30e4603846a2811709be44f2001c31d0366000c00f80e9005210640fa83ed051e34fc011810303f61dc46de82df00a2193c06780c3016a439c68e40b5851e106416f872b195609646c94023805207d487483ed051e1cac20c8023020a041c05a832f056204840bb94de824345cc0bd91d30076087c2c2880e816b041c08280b502ee525205ac3ed051e52dc52480b480470e7c01481f521d21cac01140e9863a06cc00f85190006042420c872b03ea43a405d839f016b0fb4147841903ea008c08281071b765194947801921fd008e20c821b0b7e32aa00fc39f000608fc011802b142a00a418e81b311321cac2e880e90206295462782491a2a22bc2ec81210c12007c45b80b509e21bdc37c86f320fe3af475d8eb308de3afc5a184470b0503a6074831d0366009411f40e9804608fc0018cf31b420c740d9844b1132106407482230b0a15ec2db802b142a1cac2b085d7291e22dc45c814b20fe1fe429a906f137903a618e81b3047e1b0433c8003004636842db802b142a00a444c84190b7e0cfc16f82e500ce1abc35e81c102d24334300916f0e6217aa011c39f004502ee2d6844f02f6434429691d323b9008e11f831d0366000c395834b0aa208640818023017603a4947842b0106096403640e982061b0433c80250e56106439185bf067e0b7c03381c102d233cc1a5834704d603a219fc72b077619b41a2916f08b20d4a10cc31d0366000c395834b0aa208fc33c80250b5a07d419f8105020e36eca4a928f0a0605a410c8561219a14b4021870d0cb6130c073867b14710cfe18e81b30832086c18e81b300061cac1a58551047e009420c87230b7e3734070833e86a7227c142433f863a06cc20c80030e5600942df908b0b0a313c33c88990ac2010c3868ceb0a76045c03382e50906334c8038e7d1a6a3f2a19dc59f0b3a26d211fc23f112d0c469a888b885a31dec1a9423f873e08fa124c5b910d908fe18e81b3000619942a881030e5610642e8824905a20c44324833f0e460cec0758d9d1a22) (ReplayFast.packedGroup 6 0xc0d481b70362313c0a483fb03730cd40cd8b2a836f05b41f781f3061e104c1708e5683630c742ad8002835f0be44d241a9a2e230420bdc387035105d61fd83db0b76175c40c81751b8622da0bac3db0b76175c8d2896702e30be45f641498b362d52062c2f90175001e5a78007029102ee2dc83fd0d9d001ea3f80c5000e16ec2eb88b721060c7400190b515020f6c82185dd01da06241c280bb14ee259c4b28aac815b16ec2eb88b703da0cd44588869009a0c32003d47f0b76175c45c87f92986052ca6c80ad016e0f8c06288b721060c7400181c7074205c41fd904311aa1774076804d027605840ba800706fd05d645b908312ce33bc2ad8c6682c31ebc3e0876307920eec14b926f0e090316a3f85bb0bae230c43f831d0006031455490b5196e2a02062d47f02c216ec2eb88c310fe0c7400190b5018a30640a8ccb718bd03162dd85d711721fe4a618151063a000c85a94d9016e0f8c461887f116e420c15e83a1018a05d48d28cb7053a31b416b835717f905d600e8c28818b16ec2eb88c310fe22dc841831d0006156c0b885dd196e0624632874f018905c618e8003216a30420b4ce4516bd05865a78a95029216ec9f1414980d22bf200ed331003a4752091c7cb0519041e0cd867c820b0c3c90b808702e1039e80f8533204d028e2dd82c2810f07e438f4069863a000c0348563063a000c20c8e4b03464f9c1d0809101ce11b40cf810311b63764a298115038e17442b581dd250e13bc86686d30cf20b644a680871cfa3c3c7da8fcb11d63f5a034c31d000601a4046806901464a6a05cc7250939028e034831d00060e84459875e811b077c8ed406988320c740018069258a4eec84c93e70af6028c8459185007252641d08a550ede1dcc2b58fa71ede3f2c99b8cc11f6901a6034831d000610640f081df0436087c08281070b0a023405c849280d30c740019171074217442b580692146048c0ee8ce302923f5c7cb8e7d0a7a3c3c7da867911d63f2a0a4c1dd219a021c3de412382c2124a043d0a3074210640cf81dd1b760e0c0a4908a80d30c74001841927ce45c42b583a104921ca439280870ee601a429e8ce701ce1a6a043c72b0e5210640fa876d01ce0a1c00c808680d31caca41831d000617442b5876f0ee6175c27894a7117201a40918990829318d42c294c882471fe44238b410fbe300a07ecbf71686318a074c26d0fd102e66c981488153166c72084fd249101164c093e31655000e0d9804501860484001917109f608e40114003808a0c740d98807008a0c740d981210186000c05c80a9005228541ce85d9116e420c0148175144502e60b48045063a06cc09080c3051e000c05c8045063a06cc090828f024502e67038029067605ec0d780fd01d2239c05c41af82f60cec4e889c7138a0ff41d5417b805253444e58a13136e27ec51289b91d5631e20b4c31d22e206ca090c1210186011418e81b3283213ec3ce80228243011418e81b3100e030c0228169063a06cc3ce8109024105a60228db70b6e030c0018169142a176445b908302eb273c67789fc817302e44d74169863a06cc02291711b6e16dc061800320e20a4c0b4817511ce27da0bac9270dde26f20b4c9cd138e24544e286131355037679b85331f51030e022831d0366030c0b4802b02ea201c06e417587da0a3c9b480a904690376022802b000604240df8045063a06cc147817501861e940228169000636dc18e81b3046a15c420d8d9d0326349c20d87851c120a3c86280dd10021b1c0bd90de82d3030c3d28045063a4dd40d940c3808a0c740d9802b02d202a4084878507da000c061830f214235fc3a78639041a329a061c31d036601140158169015241c406140a98f0a106c70483ed01ae02a4a7185ee8187000c0228109037e36dc18e81b322e205a43c2841b1c1200ac1f6828f218a02ac06e88010d8e030c0c98d271e8634fc86f876f0ef61a643e640c3940620e445c87f915d652c451e40a987da0a3c06b80a909d60adca1780c3002905ee34c81b882d300ac022831d03660a3c0b481758d3e34ea0b4c045063a06cc8b885d10f7a38dc2e8831d036645c43de800302ea05a42978193037e3d0a0bac00305de05a618e81b3008a00ac1478db70247035c853412180061d044e74045912e011450d41178b362882022c045063a06cc08b87a50242011418e81b3089638ec08b412188361b0c0b44117822e05d43cd85bb0246011418e81b30ba205ec0d78cf324a606c42cd8c63090a04820d8c5bb0f3606bc1fd94f72086393419a80ed03124c346f281b1061e0e249cf41b197fe25945fc41af87f651c43aa8a77274e2ab20bdc175022e048c18e81b302f633cc0d78615024106be18e81b3022e05d40bd925307f6410c47d80ed0d5e4c346f2825905c505ee3cd94711966185453b4175822e048c02285d102ea30a4242817b17ba33cca5194f682f7047c2f94175822e048c0bd8cf3294653dc0ba417b8246047c08b840902460c740d994f710a20cd43988189112a2f720bad25302ca3804204831d03660cd44588851031203b4398930d002a2f64209826306e505a63b18d9d0e921a6c37d4123808a0c7422581b281c34b2c0eb40c599de2fb2022c045112d01c601589ce808b000c18e81b3018a01143d2807101c208d4679925327aa052c18e81b309f6)) (q (ReplayFast.packedGroup 6 0x30620eec1a3171902fe0f08089034602fc24081dd18a2307c11e8c3e83bb078404481dd03de07ec5ec83eb216d07ee2cd8c590e6e4fd20f7c08903ba068c5b681e10112068c5bb83eb081e01545ca8351031211ec93d816b057507865a78089017e313c0ee81a3019a07845f782eb07b208fc62c41e183462e4a0eec3950929068e2318e4b020615ec2c381a3033e374c11888670029022604485b701b3156c627408981b22d5404480d9132e4f8c54f40d98ab607bc20e85cd011203640f08c4f0b6e390445b88b911521fe49ad81dd041107860f7841d0b9a07ec10f8c4f0312078472041fb94f6036606c859b03de313c2db8e4111721fe40fd935b07ba4f8c066800706ca226458a8b1f041b0fdc6ef41fb989e3904461887f01b207ec06683d90e72296a0fdcc4f1c82230c43f81fb178a07bc1b28a7283f7313c72088c310fe03640f78007148637041fb836514bd03660f7841d0b9a022400389991c8222dc45c88a90ff2036443281dd843e06240ee40d98112266472088c310fe22e43fc81fb019a4d6c06c41fb8112266472088c310fe22e43fc81ef000e24f49ad894b03f60d944b641fb87ee53c444c897683df07ec0f7820d18962d242dc93e2841b07bc044899683f72a3c0f7c089152a07ec0f7935b0ff222e47208c4f190630420f7c1ef000e25cc2dc800711110826003896f27c62c5a0f7c1ef1906304a0f7c00704b207ba0fdca950b3602240fd80cd26b61fe445c895d019a4d6c3fc887702ba0f7410487391729082620f8ca5293a375a0fdca95011208640d2825b04124d6c406907f03f6189a104c007041a082458d425b800e07bc3fc88b91c82204c62742198b36086412d815d0d4a0ddc5f7425b87fa166c003820d1c622c6a10cc00703de1fe443b858b043107be9ad897b130a2c8a06cc92d1abe24ba044c0d91196036412d875d188a09ac12d80d918162e940668de9011207bc5a48e55186507be5878b6f03de2e22044c5b7174a03346f48089171a0fe414582f310c50a2e1fc85b717ea09c61bb88d484d72a3c12dc0d9174a03343ae8a9526b609663fc88b91c82313a11cc14b0989036606c8c488447302c0f5822318ba2fcc5a98271172d088e6258be904032d0c8398bc483df0fdc1bb8c6e83732e8c5a18bc881b3036454a855b019a4d6c3fc88b90b3609242eb40d98b36143c12480d903de06e4100823927c24d6a0f7c0d91c96067c0d1850f1b72040c048859b122607bc12c822326b61fe443b8bc517d509662cd8e4111721fe4a59812c81b3392c0cf81a30a1e36e4081891301b109160038a66847f0ddc306423d97362d6420393c30592319211ccc830447001c5dd4201990609241118c590f06057427e81eb0ba622dc45c85790ff2228c1008517096630da111c007019a392c6dc818904320d445d04219800e2f4a0f7c1ef1826088c2948007043230145988c9f0f062f6418d8b768447143c6064219819a143c5d841ef800e2eb42db85d31172301459887f9269d036654880d92936253c2e940ad815a248c53c8a8315560ddc1fb81ee841b001c4b941fb8e620e549e841e7996a31520f0c8b7115207762958cb08373024472581030346067c6ec812c83630ddc64441a7990a4e8a0bdc35b093d02b60d38a4c808b066c1a84007815a011418e8007019a000ca3592c5140502b60bd831d000e2e4c056804500ee16dc06685d7118621fc6af8aea82f70c5c022831d000e03345c98003278627ca056c31d000e01140668ab8808b0c7400180451c5e02b20b4cc291c9e2f72056c169015a0c740018045000e2e4c03b85b70a5e51742eb88c310fe357c4c5817b036105a618e8003008a05b40038b93080a0e84a2e8335031213144ab40ad863a000c0228007172601dc9e188a51a16101419a819b17da350c5ff4045863a000c022856328fd011602280ad02d20c740038b93080a01dc2db83350bae06240cd88c30e9e06e2056c169063a001c5c98077008a07741a685b70bae230c43f8d5f150216dc2eb88c310fe357c45c87f9051647d462080b71852101419a8199116203d43c180ad27e9077618e8007172601dc0b48045080a16dc19a85d70336230c0dcc87f1abe2f72022d079063a001c03b85b70bae2e4c2028335033605a40018045053e29da0b4c007172610140dc8711037205a40038b9314322ce20b4c30f063a000c1d0800700ee0f9c8a481691c822d520b4c40b061e05a445b41b9863a001c5c98077080a06e20dbce2f28fd02b639980ac8353101419a819b12fd001e18e80030ac6001a0b0ccef17dd01a61fd94f122762692022c04514ed001e034831d0006001c0b081b713aa42642ad857b03ba06a4a6885d7116e41fc56f8b0b16862c120eec06902c20c740018007036e156c0ee8ab913aa078402885d683c3230c43f8b0901be53c20eec06902c245c45754161863a000c003816d02c242d484c859902f60e842ad81b107f602440ebd49303cd06c60f08c1e83531ebc3d04161800e0c740018e2f000e06a418e8003278606dc1d081b1189e075c0b68069112605840f081dd07b616ec2eb91a505ee13e44c141e191ce2f720b0c3ef0f5e05843d0916d1bc107761fd819b066906a618e8003000e06dc0d881a9189e075c0b8859b0e3621ec5fb417187b60fec19a91a5033605c20ebc007063a) (q (ReplayFast.packedGroup 6 0x16ec0b5808101da084c8418875196e357c5ce4081a4760054040812c82d7389c46d415984a62b020a8c961158d053e2048405170100860108c1081a31674a2e402181a2008404480ed0b3e410a068c02101da001c06882070b760fec1099083103e21d4487815102b224b452183d9178a10a45228a47029e4e9c529415987b644ec6af941b126224bc1bb8933029e4e9c49f415187f6084c84188750dea0f642148151125a421c527415185ee0be449d40d18042081c0a885bb01da0fec109908310ea034407685bb07f6084c8418875000e29bc5e288f514ed05462dd802101da0fec109881f121e420c43a80070dea0f645e2842902f605440ac8cb7048229120acc24117d905461fd842902f629cc0a78a53196e2aaa0a7d3bd0d5e099a09dc7af09ce1b0c3b187430dfd01f645c87f900f900860108c10826301544a24021804204c404486ef133904c61038a4b126e44ec43b87f90e3102de82191a5058e336200ec5bb0b3e175c6a188b721064cc445c87f90b3e1954a6c80b70276420c00e41078e9a06ba062c6af0e620ec2010c563004102f647a8bf681770ddc08340ad8cf2255204cc3f91581022602a8afc8043015400380212936022404c80bb0b76175c45c87f9015902ee565816b0ff222e42ad889d15cd02b60568b3326b62c5a056cc730caa301c0ae8baa813329ec044c0212936026405685bb0bae22e446187f910fe02ec5e280bd018a4d6c0988b55011231cc5c441318d860b8c12b8bf6818b0314068ca5b1abe292a062d3a714ed02f605d83fb293616ec1ec8819234a175c461887f178a22e43fc887103da02f49ad81fd03fe0c7c0628b2716ae23d46cf8b0e818b31cc14e8c3d0f060ed205ec0bb07f6526c2dd85d7118621fc5e283350312286453b839114b502eea4d85bb000e091458d85d711721fe46398bb8815b0264010949b00aa076c106949b00aa02ec05681e515e2175c461881718e62ad2056d35b0ff222e444e8e390ab62c1a04cc021293602642dd85d711721fe4056818526b605445aa40ada936175c45c87f900aa17440dc94b10156027604888c102610266010949b00aa0264104800715a206e455783b31599026602a81c3018a15bc45c88c310fe0342010c021013a015457185bb0bae22e43fc809903de078204cca7b004302b401082190b76026427381dd029e02f4525414f8b76198205ec8c310fe2f146af87af14b64e9453b409987f616ec25881fb0b3e218c82185d7066a22e402687f920de52c49ad8159029e026405e81518b76167c2eb88c310fe054210cc0ad04320082106ca371566083445c88c30ff221fc9ad8bc51abe2b744258ac284330154104c9e9040e0824106c5d70ab60142104c8b911861fe443f935b178a2b7455a8d5f04822b0a103c05514790086103871507f616ec2588055000e06e42cf88632086175c19a88b9009a1fe483794b10276008404c80bd0b76167c2eb88c310fe32dc5e7420780aa076a05dc3d900aa28b451f85b907fa02ec40c82eb06ee28bc47a8a3283bb167c0ee41fba8fa06161fd85bb07b246942eb83351032230c0c4837710fe0612062ca2d147e031451d41dd8bae22e43fc8cbf2961070e0038ad1155e031456a41b9800e29b45348a430ffa28c20d8c091026102b638a80ac82d728d49ad8ae4815b02b40b5418582f60e447018bec82d717444ba40d18ff207ac9ad888329aa2ad40b58b02815b174402a855b0b9e092432d800728fe174c45b88b920fe1fe40e180ad03620e540dc8cff11b602ac06884c9025612f4507818503ad070e124947f0ba622e43fc88b7210617443de81151dda070c0ee8a7b03df4d6c60541dd822a0924a3f85d3117222dc84188c310fe17443de8eed03862f1421182490ba622e43fc8a7311b602ac44141c38ff2001c45a947f00aa2eec0f081c303ba31020f0c0071765077615e87f928fe01540e181fd0042076c39d85dc83b7001c56941c3a8fe001c51e8a4302ea29c20dcca7b26b62de421c8c148363001c5c9947f08c102b62b788b71172230c83f87f910fe06c40dc80ad152106e69ad8222836315bc45b907f000e2e4c5dd81b90b3611820c2c18503ee49020d7c39528a2104c0d0801480fb01f4602418d931608044c0416b87be1e0c1fe818d23be11aa05fc59f07ba1efa044c3f905d6218a02ac56300a9018e2db8bf11b322fb202acc4900aa1d74627808900aa1aac03180cd1bd216dc05f859b0ba6230c5a78bef182221fc0d840bf9726018e04480550eba2e9462785b70b36018c6f486ab113202fc0b58b4f17de315460883df041905ae0038bc0817f174427a86a9130e3df480181af12ad018e24081e10511015662480bf0112316402a806301b216e42cd85d3116e41fc5a18bef2126069420a93eb072a15ec41b8d6921920ee4608862d06d9018e62c80890a1e313c2dc859b00c6174c45b907f16862fba06dc5b903b5018e84981a5072a07742bd816b288a081a02ac55b0112316405f81e1276e16c400385d1038630441f590cb081e0e9c9d5888724fa015406480db1b92389423f806324f5070e0f085b90b36001c1fe81c3133a31a417b82f1162507869db81e1033e1f8c71241e18832124c10f815f00aa161414c41dda126069442f40bf817e2d2404481e1017e07742408c4b080e30ec1648c5f2786) (ReplayFast.packedGroup 6 0x16dc3a887c502960f5c0c28c29173e0df41fc88191c3e166c0378c63070204ba0c2c17b01a64ea406b84e7182205f606987c507ae1d440a580d506fa01341fe859b1c3e01bc0978381189105ee06b91bd152905d66148b6b161505c63d78e1b107a1d3476586bb1c661c74959869a82b333f433c8257072609fc3438c852359040e081896a8247001c4f6405981aa139c4b58059026d035e04e8a1a81a7225c04ec091013a056400e806307d20e9c21783c301a6035c15b83f50b3e05ec26540d38ad60564031801d07d20e9c21783f50ba24f0c9e08123013a167c27780d31725056600e806311960fa49e193c1216e0e9c21783f5013a167c0ac88fb1615018e0318c1081031a7c3d7924c80c7018c04e859f0b76176445c87f9296202ac82180ed11b5018e031801d11e62bf2031c06315fa37a40be8c1080c7018c5718063014605d404e83dd15822bfc32e8afa80c705d42e8855b04921ef40318b77182602742cf8d99181d018e124801d0102044404e859f02e2536c0c28fd3170609c40314185a9b6027412483e10b3e2e3c0c28b7506ee20620c2c20116d905c69f7824902e105d600e85ed02ea061400e80fb15c6007407d856f15a6230c43f86a2830b007407d809d0ac620f42da8ad30fe22c020bac17518222bf40bec01d010202742b1856f1172230c3fc887f26b62f145fb41759822156c1248afd02e302741ca859f034a175c45c87f9047241ba0b5c31f02e9034e0be88b0813b007404e81710122034c64c88c5025a15ec2cc80ed030a05ac4588405080210248588c13107a2da20c2c01d02e20eb40698091025a03b464c859920862bf20bac4070f060b0207fc38710c103ee353929b23b603fc07d869d033e38949c9824682e315ac00e809d0122337444783a9047619e419891c708aa1cfc542409d813a00742e88a9501224ea406988c1026d02766088a95003a034c64c859920e205ac2e8904301da02720b5ca95003a0eb457e4105870e04120afc2eb054d03a630e80e882a30fac325414f8bf220b20a4c3fb029d04c61f5851082470fa495d40f985360072061c1c7018503de18e81b280070c740014077863a01da015c1c70055032e16e80ca817b1eb432240b7891e130a044c7ad1bbd009e01380f6810323cc0664055845e3da200ec5630039008684181ed081247540918868803b2d3c624856b00424f0c2ad801d0112008445283a70b3601540038c4f29a202f404080f9016e51740988d6b170d04c601083a7114a166c04080f928ba390445b908303da41fc27e843d087e35ac5ce8b9f0f06475499893bd256e03bc07881990d621f1a05bc021114a015405b40f99c8222dc83f802100aa25144c88bdb135210f44b484f9132a103418a40bd95a625e4a2e8d6b172502de6b581508113007402a808907be2a542cd815d008a1482044c01d0ab6001c62785b714de4f8c4bc40458b760c442eb401d8ab600849e18021003a22940448021003a02dc6368c6518be01143388bec811302dc2dd80890b3a174c45b907f0042007405e8671026203e407e4131804208f463340f9804216ec05e868f0ce203e46678c5881f32dcc0228b9e816f0074044802100aa2294a6880b7017b0fac9e040b796162c2467d8ac68113022401093a9186d022601093c3003b00840038089016e02f446585bb28fe045407c85d711721fe49ad8217003a317a07cc3a728fe2ab45548409081616ec6cc85d314b622dc8b2908320fe0ee41dd82150f2603b43579352817b008446585bb28fe02f42eb88b7117241fc3fc935b01fa316a05ecaa514ee2ab40228a9e816f00844658089022a001c5378bcf003a2f4a040ce411172228c27e80070152145c192832917ad00866088b4f0ab60082026c5b9010100862b18089009a0084627859d07b620ac00380b7017a0fec2dd83db2086469419a881901da0bdc175819b06ea05245ce8b73012233744a181d7025a097499040bd800e02dc2ce83db07f6469419a82f70336052405e93a717dd02f61208170816f16741fd85bb07b602dc5c982eb18d102de2ce83db10560fec19a8bcf03364e9c5d340218112008461f802128b20fec2dd83db2086469419a881901da0bac0c4819b06ea2e2c9c18be6809b013402a8021016e0f6c17b8e51186d02de58583fd1b8221f44388aee81373904619404d809a313c0988021290226a404d839507b603e204dc007031a25e2026c56300aa5344010808902be0134628945907b6026c05b8b9a813751641fd85d7103222dc4b3837505ae2fe2026d4590da60f6c04d816b1c9e01340ba80bd173105d61fd83db1b3d01363c183fb03da390427e88b70af2367c82188fb1c460cd425284a7009a18dc2a4416b87f60f6c0038bd32086469440c833501da0bac1bb8189173e0e445ff409b9886026c61d415f81120084a2c83fb07b620ac6368d9f02ea2e720a6c67f0d721ffc471402198222d3c04480211afa44ea0a4c3fb0b760f6c4d091a510320cd482182eb06ea0ddc0c480ed12d24e0c4c040f987f6367c4ae86cd12d10086010899c81371e0c1fd85bb03da166c72084fd116e410c0a6833511f615e4026809b0cfe03e4254408187fa2062010cc1100421f141dd875102be4edc06a890101120fec0b58149010205ee07688b082d71f141dd875102be4edc06a895307f6))))) (q (q (q (ReplayFast.packedGroup 6 0x28ea014c0230052042400e40df87f6037a04cc3fb0131058657e8b6b189d047ea3494a302de047a0adc0231412249c37789ce8247008c00e81228277008c4ce856f116e420c57e8fdd17250486011899d152a167c21840d980460362089c01d14350106011804081b34ea40694077804600744e4404185da187a011c0230081012e70294ee8047044c011813b15f9008e011804193ea0102011d3671c761e9403b87630e624e9c011804b0242156c62780d917dd01de5c980770046012c0908563036e0bd2025c04b178104ee02587a51c7e033208ed3ef189d012e0258113a6ce38ea07dc4d112d102362d7944e8097023402589e480eb01d454a408d88221e94869808c81b310040cd88f10fad0236046911b189e2a5403a8a1a811b446c627856328fe2a540468c48815b016c0de408d8b6e236203bc023133901d62db880480974d9c03a80230fb2012a028ca1b17262fbc178830280973044011899d00ea01449d3804a80a301d43d2807727aa1d8c028873114362bf432f8bee80ef01d4025c3d914362bf45c9837d009501d62e887a5004601dc03a407d88ca4d842fe895e80ef1d8c3618e490df61d0c34d80ad0ad613c203ac55b00ea4ddc6e283a90cf2023414240759822008c627867907521e9403a85631c36105c3a686af0efe267403b824d172616dc1788afd01e60b4c706407786de0dac0ef8333050501d60118c4f133a2e4c1788afd00ea2fba011d36713ca38ec3d2807700464f54627407781b2008c03b87a501f62e4c03e8bcb0b7600a44ac89a7175a286c5d38b2106f6047207dc0d90f4a03ec014880b0e9613744ac82e7134e0f041fa85510206044c2dd8a1b06fa04ec08e8b730fe62e6209dcb550fe62caa08ec6e91c6a21d2089c3d90f4a00a44d384e7139e2ae45638adf16020bac1838157065a1c5c2828a0682072bac5008bd90fe6302a07dc023189d036601180d88157030c5d94023a6ce008a040c3b929ad008e4f29367004501c63d38025175d0166233933700ca086a011c0231c7500960a9815714f9008e012802300b2083c00187a500e20fec0d2810309ce269c45a8a1b299e206c84187f910ea02042cf94f3243a31045c98b21178e02ac374817106f62e9a040ca5b14de095452840718006047c0cf813b14f60b6c50040598102009401187a500e203dc03e80590b3e040c4d383f301f6273c5638ab907f20cda081c025112d01664de8a3d00b200aa040c023004a01c407b87a50102269c1f98ae301f7269c0dd4081804a067a038c7a51c7e04ec038407d819a2b4a02cc9a70911009602c84e700461e9403e8c11004a0e5420b85631c3620f43a68ecb0d7616142bd85870b4602046bc84d509b21a6c6ce81a681034b8c8f5872f0d3618945da4025804a01f409d84e7023a0584841887510361fe454a8b4f1726310437480ab06ea0202012c13b004902060488679147206c203ec4e70101016601194830b6e04543d2805901f60af43b193a70e62158c03e83fb020617540ad8c4880fb03ec3ce802300f903ee2b180590046520c3d28113030a0fec3eb80fb03120e5420b8e1b107a1d3476581338266058a0c2c7a50226016401194830b6e175445b908319de2f641ca84171c3620f43a68ecb0d7616142d18133031208442028b9282670dbc8f5836d0bd20ee41e483330565044e01194830b6e175445c87f9152a17c461b4103953e234453b40fb8fae066c5f7407da90616dc03e85d480b31e9402c8e3f0f3a008ca4185b7147a2bd46618ab8816b019409640598f4a008c012cafd019a03ec18e8488804702d42db85d10046016407b80252752061c27d8103090e15c44f08193173a30945e7811306fa0f640a589a31b161f22081c059004600949d484fb0ba2061c05a80f70b6e14bc3d281030ae2064c4f08c5f179e055c089cc251c5a2f3a081d1db22a21d448e9918c804b0164011802500562372012c02300b218c4012405980461e9402c83a30469016645289e50047016401193a91c75008e02c802b020642c40114103a78638ec02cc103055602d40d180590346040c27380d50a5e17440d781030f4a02d40d182ab09ce03540c280f715fa286c5f78c490fe62f0202cc56109ce0354356813300b2044a0d7c1710ad906163e283b9076e0eec0c286950e3a449441d41a392a6040a0c2c7492471040e44b856b0ac6040c2db87a528b2175445b88b92106228c57e8c37189230b467784fd087a2fbc28a83951c3620f43a68ecb0e2e058e35d85850b45040e25b80b50b6e1e94066937723b620bc0b181890e6251642ea88b710b621cc5f740b5830a1eb462a8185020602d40d181a58f4a1d8c398813b274e00ac4fe89cf0e4e000c15441a382061e943d0857b0ec61cc40c280b521322bf45e093a70e4e2fba0cfc02b140106163d282cd1821040e3d282cd1c7502d63d282cd0ba2068c5d280b5174a1e941668103030d05ee06b807b02eb030c5e04159999229ea097c7c5076e1d4406a820480f7035c06984e700f605ec06a850705561ebc09d89a7182216dc1be83d916d62b1c55c83f9103215cc2ba89d50ff605c456f407b81ae034c0bd93a9025e040c0ba80d302f64ea460880d700f6034c0bd812f02060c745b5815915bd04be069817b2752304406b812f16d62bf2097c0d302f64ea406a80d709ce) (ReplayFast.packedGroup 6 0x362c0bb8a1102ce349402440bb804601dc2dd813b013a03dc05d80bd07b2197462a40bd80462efca738d468177008c06c8c5729ce4ef2043c023080a16ec09d809d01ee02ec08b8c8717820f6404340bb81b2304204cc023013102e62dd86068157008c2b7408780462c32042c07114f501ee1ec873880ef010462c406980822a5a031c041133d00b607780f10046065c45c859d08121e0c2dd81ed07b231a402680510232046c95788df0f86231c3f2844504561f9c18f802c80a30f64044404b98860106025804100a2008c034800706be000c0318db702120fb4025878500f6106c3618e090fb6335c14790bd00ee1a7c34b937f021a435c6c681c50c5e194c37b807f81ba006a03dc08700f62e4c04282f100d201fc011800706be000c031907107f236dc2db85bc810f02141af802300d2000c031804b172603cc3bc408580d2008c1af800300c625140118069000e0d7c001806300fe41c4a728b9300f60fe46db8711035101fe5c9807b010a2bf40118069000e0d7c00180631b6e03447ee9083116e390403f408580460d7c034800300c6267203dc35f004601a4001806300961ebc0c2405191320332025c05100d2008c00380030096014403480030046001c1af806302120a3c1f68785083638242e88237010a2dfc8538cd500f605cc8b6933b0d1a130416f87990002032c2d9909c80f7008c1af80690006018c0288007051e0fb420d8085214e4cec8b6811301960b7a025c3a10172012a03bc3ed070e021c082830f256a485c42a40518046014404e80f700d301045e040518082033403480c3159e0d7c020806901862e4c02880230b7601dc88b8dd112f101a602080cd15fa01045c98051019a008c0348db700ee01ec7ee80d1210622dc720807f20e2048203fc0230dde2a340bc8c3a80f726940208b9300a201a403d907105e653942dd83f90046218c121407b80ee36dc5c9805129020fe42dd80230bb222dc8418cef04221d6c4c0407780a201045c9802312e61bbc0688a6f20e22ee2034c5bb0046001c00e89d30b4a2462028c04106be008c028809d01ee2eb2028c04106be02ac1af8041019a048c034805115c501a608f8a0880a32e4c011945d033d010602887af0046010403b837d00d21d8c3b58f9680ef01443d780230082071c1af807712ca22649d3825f189d01de0208051038e0d7c03b807b136625642a8810280ef01443d780230082071c1af87d903090146011804100ee14243fc8877030e2f1402880690eae2fba034c0770082008c2cf81871f060fe45c940518082061c1be805123b6062403b859f0b2901460c38041004601442cf879b237a35446db810712890146020818700a201fc627855100fe36dc034407f86fa008c5b581628083286c0208023003a01fc353937711323714269407f8082061c03f807706ca167c011835f00c600746db85b70bb222e446187f910fe4d6c5e2856317ed01fe62a80770b3e008c00e835f00c60f646db85b7017a25a40d583f71bd22dca03bc0511529010601180d701be1ebc0c3805100fe01044b2879d274e313c05d807680ff1ebc011801d0f3a043c77680fb128a01fc56340fb80461ebc00e879d021e3bb44ad80fa81bf037c08bc02301ad02ee2db83d9004602ec4d786ef1235037e1af8051030e008c06f801d022e16dc6db41178046007457e8023022e1bbc54a4117a9ca045c4d241138046174469140df82b626f2046ca3d128a06ac5844051804601440698187011a037c243855102c1037e0c3808d06fa014406f802301a61d440a591db0312074c40488bb0add037e0c3808d06fa0f646438afd0b76008c1fd8818811b008c06b8051811a05040c380df11321ebc4d99377105e014462740df830e267406f837d02250146398802300a2249c4108969130236b443c83fe82272df462a40df811a050450d4099a1c20072046c113030e008c046801d01322ae44e7894505ee0df4a5f40998046007406f408d811a044c0c383d9004641c43ce8db7013216dc099946b128a076456341338b6e008c01583d9026637445c941338ac6249a083c2f705fa2ada046c18702260234011801d02de061c01180df94362dac063c551189d023608983f10212313c2db9071005605dc0c383d902662c24a3589cf128a02f4044808d158e037c0638106826731544a8811682270c7401181130b921d2c0848029003a16c409987af1ab60b9c1db8881085a233c8c681830286152c2ac92568267044c084818700d32bf401185bb169e01a443e88710fa23122089c1870046044c00e802302c2286a089c1870226313c83885b728b21e741ec80230132176463488b71186420c43f8bc5084e0dd4099894505e22b1a099c7af17de084420b874d1c3620f476581890265044e0898c4e822f0fec1ec8089017a06944b44113830e008c089801d022e05be4e7894506fa2df45844117804600742db83d916d60fec0b7811718d1044e6279071004600ac089818707b2068c2db945915fa069601185d9118621fc5e29043015e2fba0d1d4590b6e008c04c81a3161226946e88b9c8347022405e896880f7008c1af807b1819067e1af8986828310742e6831d0f0a008c00e888b0281061608781848337008c838801c830f0d7c60841858c7a261a0b8c143030505be3e9892505ee27720b1c92b16fa)) (q (ReplayFast.packedGroup 6 0x84015c029004600ac024802d0b3e01341fe8c2300b2388a026c59f0b72008c2eb88b90ff21424500402d802e2a52015c041004601a4024802d009a36dc627802b27de1bbc585404d8082008c8de8a2a805b01040118929131a00b48de811c8093158c00e402d8082008c494879b128d007600b8041004651fc00e80770b72175c45b88b920fe1fe4016806326b603f2016c01700ee007453b8a9f002e51fc01185b90bae230c43f8bc5116e41fc5a18045005a36dc2018851060e22ec40488b910b21fe403d893d14a2055c1bc83df01c242b4195806f151208941d28604805b005c06189b0803b005ca3f802300ee16e42eb88b90ff20124284807b002e51fc011807700520074010802d0046005ca3f80770b72175c45c87f903de01260248c4f002e51fc03b804d00522a043ca88131479012600b947f00ee013454f852f0132005ca3f80230b72175c45c87f9116e22a483f9083005213f403d8a811a3601240f490bf20f9026600b947f0052008c00e8099005b0ff401640998046007400b8029071a2a02034c01700d1018e6db8045002e008c2cf85d711721fe428494d526b609849f189da809b0ff41ec80290046388c0268059818a23ea025c01714f500ae00b804100462a0c4c68b3b27c601047664021804600a41c6801c802f00840ba80168043008400b8077199221f443880aa804330446b58028802f286c00b8021033600ac0148023003a222c022804b28d601461fe802310a21cdc56f404b80560ff40148023003a222ca35802da86223ea015c02900460074445805915d5008602080170052008c00e888b15fd005e0cd80450046014400b859d0056393c5f38051004200ae00b859d0095005e0f680450b6e00a4011801d051e0fc415e804100c61e0c72780b91146005c36980990056336471190430bb200b435786370e6603b407788b705ca420c1e093310a6215e433f814d0d72237c5d3816d07424a2c4638345086a1104180402d80460114727878303da16dc07c8029057a336471190430bb218dc39988b721062f9c99881990a6200b433f857880570264011801d005201140208d3702d1005e02280630046393c00e8029002e02645f6802b0c1e2e9a04cc063004300a401194130039005e02280630046393c00e80290082005c5f6885d02d1005e03180450812008c2db80291a16176442888b70e62420c99881891b8e2eb40148023003a018c2048d0b116203b41478413008a16dc2ec88b705d2098c0f6878310a2420c99885310af2128c47d867f0e620664399873501de03c405c88a301f20af42b18395181239140d083050452306400b8443004202a4193851680c700a4011801d008a018c04c8023015e410a04cc8e700eb01045ff40638082018c6858c1280c70114011801d005234dc020802311ce2f7a02cc0231a6e0072028c02301ae24840148023003a222c4a280450046018c727802903e6007469b805112f243a44c04051804600a400e888b00c625140228023003a00a4a09818c808b008c00e809d1b6d00a60148b92805716e41fe8050805300ac014804500ee033402c8075018d01662dc8023190e032c2eb402b8056011467a80d0805701dc04c804102220114068840f01360454014802b038e033418e85d10b6204c41f580bd24fa082c440917b019211fc069856109ee01647dd8cad0eee30aa069c077008a0334011802901a201040158131189e23fc0888e171fa60e2c12540d180ee00a402280cd004630446be8cc88137034403b80230b72226c04d8a9481a300a402280cd0136032e06888b88137032c014809b008a00ac03b80cd004604c49d4899911fe184204dc02900ee0114066809b1822332443b80d18ff2142454a40c39172230c3fc887f0a12056204dc0cb005200ac0e380450136030c4ce409b819600a40158077008a033404d84e701a2011401480770b72033401185d702fa528a068c8c310fe3324608409b8b72008c04d87d1132d026e04d88c2819700a403b85b9008a033401180cb152a1424406907f03cd032e0658041005200ac03b840700464ea44b194e70f25032e020811100ee008c2e887bd11d9026e43f8cc9130d026662a86b3152900a60148a1a80f7026c4de402980460074014886f008900a6014807b1822008c03b85b9080e0bc416a407b8052026403d8a1a81374d6c510407b808a033403b8023013a00746db94e50b7224f403d889c81332804011809d130d01ee0f583d9080e22dc45c88c30ff221fca6a842902d6109a014c07b0052286c02280d1189e01dc01185b9191a026c45b907f081e221c0f34029805201ee0cd8a1a8053032c50d81150052313c03b8023008a033404c809b118621fc03d8c108137008c0cb809a81a3320c0a840cb8046035c4ce40c38a4a139c09740bd881e16c41f590cb24fa220442440bb82ae054c5504087808230a2024c023147a46f4582404595fa2e4c011813b013a03dc024859f022e2f041f081530089012654a84050b7607b4011813b013a03dc069804101b2035403b8783010e02ec273817b1822045c6278bc109fe153c1ec826906fa32cc43a867d1222517c5f7907f0312063c0c586b70d6a03d4165879110d21cc41848049169e089c0af868d235a38cc2a58527238e15f43c04049804641fc3c8873102f6034c06a869f07e2) (q (ReplayFast.packedGroup 6 0x4348114187820e41420c2c107208d060e2d5882482fb1df40da417b8f522c2a0bcc1071ea905de003856914350586272875101aa05820afce751f3e041c7d641599cfa3e9c0838fb4803b00742cb4155821239c20a9c565000d037e73b8faf0212041c7e28fa10aba5292061c1591ce101f654f815300ab2f1c0aa8a6e800711443149477250e000c03e80550167037c52540039be644740af8e7302be37cc943947708a218a4229911d038e000c2f280b309da021c061884f025a0b7445640b388a218940e3815f1be64a1c31486730302098472c8e67016629ba0afc4510bee17d42fc84530012002ca3b911d038e000c0c0807304c213b40438469095e05dc08485e502bd05de2ef85e3014635bc6b6804e82eb0edc8864173a50e37cc09b416f820e3a320b6cf8d1f1604147c8416ba26a1dfa0b4cff91ffe041c74441679f523e6c0828fb682c73a7c083904c82c316a42f380991c66433c01f811e82bf3eac2128fb482bb0edc900415b86423c9a09ad0372096041c74e40a1814204d20accfb7021a3e6a0a8c285050e23dc97d808e829f3e8c7d881051f8d018e017803300c504ee09d8c0a829b398c0a0c5331cdd04ee06b8c04826b12f4257413386de126a098c55b067104be0048456824749b46fc81348243319c60f87a918c9047e2ae8565271104766e794cb1045046e06b8af6823301cc7314117820a40d2089c4791859043623b8c2c821311d4616410788e630b2082c471185903163c280c480fb4a1c03e408981f20222024c6eb0091040e2ff814e81ff151c38740598c36016207ec7bb000d03ee2d589030062232207cc555000d03de2ae8006805b0a6c49c802c81eb15742f185df260502c6344859680e701cc616407780ee02c2079c02503963cbc2108f4281e3016c8c590950379029626084af014a04b2077cfbb1a1e3dfa05fc0bf185903b661688851f4d032e07686e7019503b67a686db1e9503863109146804b071c01240df82a6055458e40dd8f6e13b406a87510aca04dc018808c80d301a422b40dba69a001a06cc4a108ba30b206bc43d1859034e06986e50dc23e02069cf890dc63f2a058c9311b62299203bc0b112e1014623285fd0bf6119c007801121b1013631187cf00ed012e77d8ef51db649dc78540038006012c026815d00a103462a68452817308dc05c40a784e60b8a00ec0a707a9000e001801c819b3cd40e48f0281971b7c7af40c98326210204ec09d0d7e2f92016c02d1d91031e28283190379031632d80719336262c3d489a8804b01c40128a60810f2efc0a980868187030c75286db1d4d030e36a86e11d5102fe80c901f08e63a2a05ec6670cde20ca05cc3ed06261c941a1402989ca00a2057c48b24d902a679d80a91ce902ae5a280748153072478440a39e720724783409d8d7e0644579409b86522efa04cc57f24fd02362d48d951c66161c9c5408988ca4d843268124810f2efc0ab8a9c80fb51dc4ff407b9e563d8481440778c46398c0e78ef4803f439c00f40759a0231f40e48d2680df3e4c73a81cf1e1101a630d86210e05018e1dc91c480b312648a2400380062a6a028c003143d013600189f08097000c4dd40498c2e48aa020c7b10082011620d9328808321149e4402d9da60a841518ec4805716ac66d40298b5233c2011c4c7250d0086232864700f900760018bbc802f15a4003cc53000700840fa802908320074011800700560a3c3f68017000602741f68d3f19ae334c17285771bf500ae016804107fa00740018045004600ac2cf83ab005600b40208049017e00740118007000600843908bec80930104015859f005a00740118007000600a4147804500922d0c48587f90e59012600e80030046001c04e80210e4225fa015c02d004600740018045002e00ac5a1890f10e239042b18a9e80570074011800700060084390802a808300b400e8023000e000c01480210e42011485a80410b3e036a020c01d000600a485a804a805b007400180450b6e008c04e804100d2167c01683dd009a0fdc024404d803a008c003800300421c8403a404993520224636402d803a000c01490b5010d0086010801d000600a485a8045005a167c024804d00b2014457540598046007400388070051013600e8003008a008c04e8007005242d4727804d17ba1bbc4c0404d84ca0f4c07f40498042008c00e8003005242d400b809d008a16dc024804d15be2bac201808c809b008c00e8003005242d404e8049005a008402280411c9e2fb40b480bf130101260148023003a001c1478003216a0fb402085d10f7a35fc6c08940805b008400b802d147a008c00e80070052000c02280171c9e012434f8c9b01fe29da024c023003a000c0228e4f000e00a404e8017021a099453b402d802e28f40108023003a001c0018029216a005c2e880450082393c3de8e3714ed00860348023003a000c04e8029216a01044d48b0b0dde30a200ecbc1004600740108023003a00a402080690b3e00b428487f91172175c2da8463014500b608b801c804316e4016859f0bae008c45c87f90a12035a00ec023003a00842b180770b7200b42cf85d711721fe428485b90046167c2eb88b720fe249c4fe93e3168636dc4ef402b802e29ca010c02b004200b403b859f004616e42eb88b90ff214241c78029124e4f8c85c89de8043) (ReplayFast.packedGroup 6 0x13411a8037028605fc0b882030e26374c1a1826d00d9083606785910b1e07fc09580e3011e4bd410642318b22163c11841878dca1b8c0c3420d88ca119c2fe801101ee142a022c20d008a483a0e3c1c7020a0424749423581ee03e42c8858f01ea455c02642318a3a4912067c22f000205a40528231019e00e46bf8d571a9a1b94a83423181ee08bc0fc81f303ee00540958017143605fc03a823100ce0f141e581f501f21da49d781be8463038c11781ff025602ac04741ff8196038c934928721f600ec88a85f7030602840ef851b03fe08be2cb8003877e000a0ffc1f3077a0f3ca0582b329a5071e7518107207906367e080fd038e03dc99b818d02ca081c0ff81bf02e622cc0b340ab8156286a0d6c415035a154a060c013018203ea113c2271e45045e82d8117209101960fa81e9043e01946fc841922464bd20c8c13f032108b60f586a884571aa413c88ee83232d8411588d301f21ddc1b881908457029407b877728ee030a114c39323a5089e78e81051e3108961678b9e82b70c8c0ad4223804a07e485541c3982e035c61a40078386001a048c091000d037e06f8006833306640034197832e001a10dc905000d06460c88006835706ac003416182c2001a08fc11f000d03ee07d800681e303c400340f581ea001a06ec0dd000d08668678006842f4a5400340d181a2001a044c089000d08562e18006811b023400340998132001a015c02b000d01060208006808b011400340298052001a109c7eb000d027e04f8006824b049400342119976001a107c2c5000d08366bb8006841708b40034209a652001a103c98f000d081642680068403387400341ff9b2a001a0fec567000d07ee99c800683df41ac00341eda6e2001a0f5d379000d07a6938800683cf242400341e59206001a0f0c5e1000d077e2ef800683bb157c00341af8aae001a0c1c5a7000d05962e28006827f1edc00341158b8e001a071c4e9000d032e2728006818b138c00340bd8f62001a05dc5e7000d02962f280068127178c00340578b56001a012c5a9000d008e32c8093021204347f7401f8d06029200cc0070b52190c00f4003800e00641e885890bca008c02b85690aba06040018025017602f409582b11b2a1aa450d8eaf0166340a05ec3c70866031205dc0070ad215740c0855502a6138c05e84ed1be602bc1308d1f1a26041468b4025800e000c02b80230ad215740c081530cb6179400c83d1078e0454219802509c6286c07182b11a06032c339402583021e143b387851a06009404387a901760152001c007000615a40a981651435000e0038057004615a42ae8181000613b41308d028007001c02b80230ad215740c081530bca00643c48589078e0f342c78433234603146ca82811436471c0019477011d000e09f808f250e000c4f78d071a3e0c2c68b413f98ee000c0ee40cb9b6232a202bc0070046179400c878907a21e1c2c483c70f0a0f342b485550aba15949d983490cb620a402b8d9509da4bbc50d812108ce060c0ef92611bd604a409f82b1073e0874354834304fe05ec4f7872922ba064c0658b4c830700641e6877d0ee60d0a02bc0070ad2157441485650cb61e14a1e8057018a1d9c0b2c07318fd015e003943d0aca155427180bd25de0782011c0070bca0f441e38581041610b40d793c719e605942aa85650046286c9d9805709c602f42768183266651040f0c467011d060e1cf82af1a75015e00393c70b0210b40b2855503ca159432d820b006e1e1409081e102f6060c0c98d29000e155400c83c7079a019c97981bf00ae353a0f2c0070b120f1c340821f23ce07020f0c65b0f0a03140bd807303c24b7463f41af800e15740038565035d07860c98d28835f001c2c0842d002e233c2aa84670b02082c011842d035e005c467943d03bf279c04741dd991e324c0828c8a835f001c2c0820b085a00dc2f283c70f0a1f14060812b09d213b486992ef035e196c2aa817b0ad215740908a1b119e46340c9846718f634f40838d3882e3165c28f817083b7001c32d87a51ac507669c0800683af19e427941d39ea63d540828f5682f72bac0bd8b08839f193405ac46900be02d20e2c747282904dea52808b811604da01ec27d050a00f49e541c389ca03543568290837713f417f41b998121ea46214137807604da0dbc829241506d67ff81051ff106ce79a81b19e720414799416fa04205bc80e416989da001a058c0b108420562058c169016214fc0838e6881633fa42a28ffe803b00740584187a07a061c75141af8b560f1c1df8e110859024e73f8e81020a3a12048c5a9249d01ee00381af012609e40958129012209ec1398a1b0eee190c37886750aba15543dd81e324e235c40d886c9120e044434287e9270605741e0933901ea0d2403d8ce9024200942488ef883631bc432186750f76078c020920f0d961a1407c8d7101ea01ec6748c10835f024c378800703c613940948d71012206ae2aa85df0bc603c400981472a39024e8d780931f3e3f0c0828fac835340c482b81052089069e72d81071d9d06960cd8f9a830b061474d419f833e3fc20b1c1632071068e6e792dc830b061481941a18f1a215a0cfce83020e3fea0cdce71020e3ea20ccc5e5032f35dc022884e832317940b3418f986e1a3c5a7418d98221ea462c418b8a9a001a0c4d0191d16)))) (q (q (ReplayFast.packedGroup 6 0xf41b18d71000a00e42938f250392338c7ac403d806e35c42a1803d000a3ee201ed2ef015100de6b88037000a00f4025852f031615042a192fb1f9a3d647b494e1238e011c3058fe506b2014c418883521f2200c1198d09033a0c7479281391959012e07b803988ce00e4232403d835e07740fe8467007317d409740379436077409840058126077c25c8005045e14dc014c46708ca0044a36401f892e37ca009c013003e000407c812301ee3f040b3877d005200047cd8f7f1f1e10840e14029800203e4091801302ce1da400d877d1f82007c04c8025042e00a465c82111f763dfc7c7878d0129004e00f800101ee004c0b9401f800203dc00f808b026e047c0698fb88047190c30b91090082439a00fc017143603e4000818d0246059c3be8769003e006c00081671f823cdc07b8f9b1efe3e3c0cd842106aa09cc099401f800203e409181670132085c0148cb901dd004e0008025042203e409180f70116047c22b808d000203dc04c801f004a085c06a82150876008c09080170026286a011c0011f81007e000867501ee4a1c0b3401d82123982009ca93188e06ec60740058306077c28d822e800303dc00b801d02d2000400f80cb000a07cc02b81e503f6086ca1c9127002604a413980fb02ba050c102822e8027000400f821b03ca07ac0b4801d025a004c3be803c80274cb416e82070221001600080130046007c01b81811052438c00280e30002004c01180cb08a207b401c818f00f500e60b4801d0002078c065801f025a3524052876901f2019c07a403781c6007400080fd0026008c065845103da007c0538037073e00e40968d490126077c05287730ed203e4608916b068a02c405a83b71f2e1e7c0dc4039803a09e40be40378002286c071801d0026008c065845103da007c01c80a5009600dc03d86191ef63bf425a8672809700040b48a1b014a0074065801f009604b46a480610126077c3be8769000a01aa01cc00102d2286c00e80cb003e00e4025812d1a920184002809303be02943be876900d708bc11a8067808a241a025c00102d200740f180cb003e04a40418005035500e6071801d0002004c01180cb08a207b400f803700f609e437282b5054a02cc0528f0e806f1df40264001807205a40658b610026019c300868301c6007407e868d000201ac0c8801f045a028404981df0ed2005c07c877d143608bc07a823522ae04a413c803704e608ac0f4836902fa012c00d80f306ba3e342998f3080cf032c0b4933e8073029400e80e30196004c228803900ce404c7fa877d086e33a409d4067807207b403386d71f09019e7c4803983da00e437286d91fa500e60f680390dbe3f3a01cc03901c6032c0098451003a007c829903f1db2041c75281291de609cc13c8fe708be3f7a01cc01d003e4824446812c803b07b400e80390182029405380cf00ce4022060c039003a038c065801308a207b405280c1019e031c0c38ea12076041c82740cf80ce419436f9062818f029407180cb0026114401c81ed01a601ea060c01d1f0100e6009802303da1fd400e80e3019606447e5401d81c6032c009845103da05a400e868d03222d8401180df014206d436e80c08047032c0b4922a803b07b4071801d018e01ec05280a700461b9c01c40c783da038c37086e3014a029c0da401d83da00740528066803b07b4052801d20d21b74809401d8dce1b6c808401383da05a400988e9014a19d4033801d0bea032c07180c701be033c7e240df8dce1b6c80881f11fee04340828e8724423ff2067c6df201a40243c681f11fe630e406b8c4a818f029433a8fcb03da05a400988e9014a19d403385f501c6031c36e901303e202840da40c783da05a400988e9014a19d403385f501c641a40f880a101834104082905480cf019c06086d50dc64052060c06720ce1b6480740678dae1b94370900a803b02942fb85f9003e032c071801d08a600340608066817b455c117401d8cea00740b4801311d2031a00ec5f50141004e0b48013017a065c00e80e30cea03ac065801723521dac50d80c71be644a402640c783da038c3fa80ec803b038c8d34013814a024c0b4884f0026040406581970022106c0b287850bf2007c096921907920eec1e7801d018314e4285401381c6495c00f8005018e05a442780db0f0a17dc2fc80cb014a0664486876b002e19d48d48a1b019e049c2c684af00ce004c060817f01bd049e2fc8785003e0014071925702d206643b5884f01b6005c8d48a1b0cea03e4052890d018e03d40f280dfa19a05b4079806d80da3c1a067c017143603e400f80cb025a01346a480f4818f05943c2801f0196038c229800b0012449c00280c70126165a063c0e30196114c00685f901f2142a05ac0b102de33a429f84b5034d029e00f80e3039d028600f80e3016901b678181051e01019e0ef8093001600242578005045d00de09480a6803f077c04980e3006e02842fd801f01f2119200fc037014a032c988812b003e07fc0b480e302b2057c62a86d70dca3e1201cc1c720a240b40868e96806f03e410680cf03fe04ac093816901c653a405280370462056407b877d0ed2455c00d85fd0bfe1c4c02286c90072019c0368017018d01b68cc81ee807309f41718039044a1e3406f4037802e038c095820d29d2033c2c8858f024e286c07b877d0ee6) (q (ReplayFast.packedGroup 6 0x1240a994e900150176060800a8093002c003815301f203dc007809503be024c0018d2700a100f607a8143277205aa007c00b01f202ba005c00f00163cdc00b8a1b01f2018c033807f007a313c07b819315ee06ec51e403d80fe019c02487690016005c50d800701ee017403b803d0a46060203fc0f9189e01fc01ec04902a6001c00b8a1b001e1da401e80bf026a0734035403d8092005c50d819500ce1ddc3b9800f03ce054c07b82790cf2004c0db93091ed200f45d3407f802e286c0c9800b00fe0454676407f82a603dc03f8af680cf01243bb800f002e286c0a980f901ee083c627819315ee019c03fc0d715e9019e0248777001e083c00b8a1b01f2313c0c9800b15ea001c3b480f9189e1ddc10780f703262bdc0ca81530b42019c56d407780ee14cc80b81cb1e2d01de80d81cb1e35019e27e865906de02040338517114e21ac13980bf026a0734299811280cf052c0ec406383ce03e460680170016018c0f38a1b032a04546768bdc80c7005c50d81e700ba064c575405d81f2313a024c00f000e00ce0a98166801f000400580171436001c0a984f30092023c0b6800f00da00c60e581b2801f00040a9801701ee50f40db8031001e004402e88cf00c603ea005c00702a600cc000800b03ae023a031ce1301c9002e052800102a603e400b92dd0016373c0fa804900b2449c9ed86fb09e50166001809303be029407c80f7014208ba024c1530002075a019c017000e054c07c806700b601fc96e80431bce46fc0198dcf082a07947c781670ee61da402c827306d63da4024806302b601dc7564049802e286c0a980f70ce6059c65087770cf20124077808680ff001c0f3815302ce1ddc0a980758cf2004a033c153000e069202cc7690ee605f41b0826d02e9013621080848097020c7aa404781923d5c3708f58807b056c812402d8096011a003c07502a603e400b80f7000e00dc016803d009a019c02c804e80f31ed47a1404d943637cc0264067800e000c04981df014a01d407c80f70972165c033800d0a164ee4385877e80cf001c001807503be024c25c859701ee005c07c8153005a00f401b800108ae17e428580538022025c027c04d143500f6001809303be373c22b84530bf212e4027402d800e000c04981df014a01d40a980f901ee00b420a821f03de014c01e84b9014d014e001809303be00040a980f7294a447425c92cf0b2e040c8ab402d800e077c000815301f2005c07b802d00f25292016c01702a6001c00081df005a00d4531402d82a603dc97d8286800f005c07c800700ce0454016805300f3474c10e821f08324b3a029c0f7002e054c0038067022a014c01692fb08ae17d403c822124c901e604b828680cf001c08a8053005a054c07b806680a7054c07b877700a64472033c067006a10540f792fb167a4b3a033d38908a6082c04f8090805b001c08a808b005a10540d6821e805b001c0a980f725f604dc03385f501b64992003c153002e03dc065805704260844838803b294a115c9c4807f02c201e406e800701aa1d944748a1b166e093c5f68b4d177e0de4016407f81ee054c065803b08ae17e402b821303b601d406380f9002e313c059876503c2034400880970162238403f40b182a603dc01d9091002e03e403a81db0426115c2fc80d10eb2004402b84bf016205c406940d18076015c464850b099d02ce07b81530196015c10881e701f2005c05980d11f82313c0678f3681a301a401dc03b007e0792065c0cb01a204fc059801701be00d401f80d281bf034409f815301ee01a2059c0f9002e373c05940d1802e032c07c8c4f02a6031c07b80d10eee1d9403f8dcf25ba0542068c01701f2034401a803f1b9e005c069cf151435034600b81e7019603e4627815301ee114c012821101663cdc7e080cf9436064c0bd40b382a603dca5292fb01f2005c05992dd0505032e0f3815301ee022c06580690025032e0a980f702e60094108808b2712424497d89bf00ce04dc0ed807503ce005c09f81e1143623a459b8b4d1d5e133ca5d8347177e021ca1a8c2480eb01d400b92c902a603dc97d80f903ea06fc1de83cb0682349c6808d4d13863572056cc4f1a4e0d3c6b2407583ee07d40a980f725f603e400b80751b9e02b40de94a50f4501d600b92c92a0a09743ee80751435031e07c80f702a600e2060c0f902a653a205bcf5302f2399205ac6df030901f67ad8ef71ea63da47ae8707004f144c013405580aa0c740ab807c8167373c0df836721221dfa00ec01d1e4502c601d84bf08ae502c2fc804e8153359c50d40a78b2e028692280ff0efd007600e8f1c81331cdc5fb40959cca3d5c0868f52810704247ab407ba0ba41340848e9e80df045405d406b8a663a52033c0010116115a030d1fd0e01014e01280ba8097000437086e52001011e00090030dce415a002c0051cea011c02540378006024c0ef92ef007e149c26384b9016e08bc2fc8037028606bc285404b9f5a04247e14047808e00140af4047a3c6005c3be806f143500f604981df08a6114400585f90bee4304257822e806f00fc0a188c92975001600280371cea04347e1403781f253a2002c047006e3e7c01e8d71000a415a01ec03d1f3d011e7cf836301a2002423485f50316114201ec61b29d243cc004818b08ad00de01b8e9101f2012a01bcf9f006e) (ReplayFast.packedGroup 6 0x4400c8015166d006607c80208027003c0bb800b000603e400c8013004300846274013800a1dec0a980fd00250086002815304de1dac3be801b00021dec3ba80f7000e00341cf839304ea2efc7b48021228e180c2fa85f7032e1b240118f2702ae026463040238e0e0ca477b8533032a3c447908f130c763c7a010c1170652089a00cc02f000a054c000877d002e00b459b8007012e0e4c008801581f200143be8c4f0002011c08a82d104ee0442007c001001600143be81531f5205547db400b800200143be815301f203dc05780390185000e00080050ef63f02000c0171436054c002877d002e002c67180f701f202bc233800908ca17d422b80210022024c0ef8003001e00a400a822f097a23244148001189e1dd4062808900ca1dec07e801880433ce4799810d1cc500660c9807715ee1f847eb401581ee002c0a980f908ce002423285f508ae00143be8018801f119c004805103f207cc0fb80ab10520052005c001000a1df40a980170016003404792c9006d00360028153002e03dc1cf8066801700143b5801b0ef61dd43be815301f203dc005800d073e09d46278079001e00840628df3029e01b438380230a6606c2011cf67004e3e62010c0230a663eac7818fb100423d9a011cf391dea3cfc79680218dce026a007cd531e5d003600580050ed6006c3be815301f2005c627814d1436033408480a280170004002877d02a603e400b80f7000e023c005809303be474c0df845708a607d42fc84b90179002e1c98004800f00140a980f90726010a002c15301f2005c003800f00020014010808f0016016c02192dd001a03c436882571861002e07b801702a6002c0078001000a001c010808f036e008a010c0f902a6002c00b80f7015e338c2338829009d00666b68d61020a04346b280af18f9002e002800f001607cc00c9273004a12f402c40198016003c05281f3000a0004003815301f2005c07b8019097a07ec1f7802100ce023a012c00f014a0014003815301f2005c07b802b0042008e0b6806d0062286a00cc00f03be002c012822f000a000c05280f901ee00f2002c005003203e40a994e9000e008c7d78fa1020e39da011c7690036011400c8125009100160118005001e00040a980170da207a401180050016003c000815301f2005c02040458046001407c81530016003ca7487690002313c0528007002e006c0ac807900831b4402e80f080471da407c8153001e53a40008c4f014a001c00b801b004605640d180788047005c50d800f0ed20064092800500360004011801703ce002c00780190ed2049400280f90002313c062815301ee209c686907100e205ec03b8073029219d433588910c02207405c880903aa01340e84023821e3b7c0d08f84800b1da400c80f902a6003ca74877303be02940008007002e001418c8103004611240208159002e054c007800100160064062800503be03e43b987690632040c0118449008204940f38c4f0002286c03880c902310106139810b05c5008e0df8201038100163b48019024a03e40a9800b001e53a40f38001018a029400380170082008c25d805300ae00140ac8a1b00e201cc73b86d70089015e127804280a7003c005801701f2054c0f3876929d200640928c4f018a077c0528449003601e403b8f3d00931e3462c404584a2006a020c0f902a6003c0018001002e03dc2c6859122ae142c07a800d00a5008e00181df00020094117822303ea0f140fb83cf015a42a498a81bc803303e40a9800b001e53a43b480c50006077c0008025000e005c32180230032044448386c90956136c020822f044607d41e281f3077a02b485480e919aa0472020c00b004a001c0a9800f018a008c32180190d9212ac26d890701f20004001801701ee16448ab850b01ea00448df804e8033054c005800f018a008c33a86430ed2077c0528025000e03e400b80f7008208240228a1b0d960f1425593f709b608d428580111bd5003e00b8a1b001e1ddc02b800b004a003c3bb80f90092005c00c806f037d01763358675106604540fa8025028e0514a1191a28033054c00380f9001e53a43bb804900ba058c05f800b03ce081c33c8019033e108405a8c0e80bb003c005800702a603e400b805b25ba010c8df8dcf082a09cc33a866b043207141f2404981f2054c00794e90ed2313c02480e71ea10126003800f0092054c00b805d0ed203dc031806704f203e462794e90ee601f40e58f1d0a663ca2033c8cf2415018e00787690092054c00b805d04e619ac33a867904f203e43bb87730016001c0f380f70f7205f46df94c12a0206dc10482df03d207cc1f780191a7e180468688271e9201dc7e0405d801e1ddc02bc15303ce01d2024c153000e03e400794e9017e02dc0e68769026a0504627400f800e054c00780d919c6025402e8176801f001c0a980f9015e059a005c00702a603e400b8a1b0016018c024800f0126015c057805d83120734738400f801603e4057800f03be019c03180490016005c50d815301f203dc0288d5d039a31f2007c00b02a603e49b0805d00ce018c024815301f2002c47b80171436001c07b800f00fe07d408a805080ff06240e6836f013a313c7478193023501de067812080cf000c0ed406382a6338c005405782a603e4005910f091a005c07b8057012620a4054404981f2))) (q (ReplayFast.packedGroup 3 0x1c0069389015e030a006c15301f24762003c00302ee0004002877b0efa054c07b800701b24e24266803b017604540008153000a1df406c803f003a03dc97d877b00f61dd43b580f9002e373c005800d07360e3c064835c801b015403b94750411002e0258e64800f000c00080050efa054c07b80e102cd000e0bb8001000a1dec0a980f70006002c0078013000e003400a808d003d0056002877d001600460008032801b00143be800b001e00040a9803502cd001e002815300021df407c80f7189e001c006839f072609d415a8011006a06a40e9822709ae361c0ca813c802300140a980170726001c000877d012e) (q (ReplayFast.packedGroup 2 0x3dc0a980050efa1dec00080030012001c01f806880130384381400780023c140018001000a1dec3be870301ee054c9c4800f00120004002876b0efa03e4003800d06ba119c005400f800a03e400b8228801b03dc0a9803b2711002e00d800b039201aa003c39f0009000e00080050efa054c07c80f70006) (ReplayFast.packedGroup 1 0x180f902a6001c00080050efa1dec00480c300be0182004c0050efa0044003c0171436)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35440 : (runProg 6 (evenMask 217) (s35440,get4 s35440 0) p35440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h40 h62 h80 h84 h88 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have good : Claims4 f s35440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,(R (R Z7661 u40 40) u88 88),(R u1 Z3 1)⟩,⟨Z696,(R (R Z5004 u39 39) u103 103),Z696,Z696⟩,⟨(R u29 Z1565 29),Z5713,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6538 u40 40),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z172,Z3620,Z172,Z172⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5146 u62 62) u126 126),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1848,Z5974,Z1848,Z1848⟩,⟨(R u113 Z2708 113),(R Z6820 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,Z3866,Z332,Z332⟩,⟨(R Z1226 u20 20),(R (R Z5296 u62 62) u126 126),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 Z2115 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2891 u88 88),(R (R Z7192 u16 16) u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z508,(R (R Z4847 u62 62) u126 126),Z508,Z508⟩,⟨(R (R Z1439 u20 20) u60 60),Z5541,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3105,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,Z7704,(R u1 Z40 1)⟩,⟨(R Z774 u80 80),(R (R Z5040 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1624,Z5742,Z1624,Z1624⟩,⟨(R u113 Z2554 113),Z6586,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3679,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,Z5177,Z1108,Z1108⟩,⟨Z1867,Z6036,Z1867,Z1867⟩,⟨Z2779,Z6869,Z2779,Z2779⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4743 u39 39) u103 103),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1321,(R (R Z5441 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u108 Z2173 108),Z6218,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7261,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z541,(R (R Z4887 u62 62) u126 126),Z541,Z541⟩,⟨(R u124 Z1455 124),(R (R Z5590 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2334 45),Z6408,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3261,(R (R Z7449 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,Z7765,(R u65 Z71 65)⟩,⟨(R u84 Z925 84),Z5088,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1729,(R (R Z5812 u62 62) u126 126),Z1729,Z1729⟩,⟨(R u49 Z2591 49),Z6660,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z3763,Z275,Z275⟩,⟨Z1152,(R (R Z5227 u39 39) u103 103),Z1152,Z1152⟩,⟨Z1960,(R Z6070 u40 40),Z1960,Z1960⟩,⟨Z2820,(R (R Z6944 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),Z4769,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,(R (R Z5471 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u108 Z2223 108),Z6270,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3024 u60 60),(R (R Z7305 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z562,Z4923,Z562,Z562⟩,⟨(R u93 Z1489 93),(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z6448,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3318,(R (R (R Z7467 u16 16) u40 40) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,(R Z7811 u40 40),(R u65 Z125 65)⟩,⟨(R u84 Z972 84),Z5116,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5849,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6756 u40 40),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z294,Z3823,Z294,Z294⟩,⟨(R Z1196 u88 88),Z5257,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2069,Z6118,Z2069,Z2069⟩,⟨Z2851,(R (R Z7072 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z488,Z4817,Z488,Z488⟩,⟨Z1391,Z5511,Z1391,Z1391⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z6310 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7391,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u108 Z606 108),Z4969,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1506 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2467 108),Z6494,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3357,(R Z7567 u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R Z7673 u88 88),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),(R (R Z5010 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),Z6554,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z178,Z3639,Z178,Z178⟩,⟨Z1042,(R (R Z5155 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u108 Z1852 108),Z5990,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2726 113),(R Z6828 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z347,Z3881,Z347,Z347⟩,⟨(R u29 Z1261 29),(R (R Z5308 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2128 109),Z6182,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4855,Z512,Z512⟩,⟨(R u124 Z1443 124),Z5552,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2320 109),Z6358,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,Z7726,(R u1 Z44 1)⟩,⟨Z901,Z5053,Z901,Z901⟩,⟨(R Z1630 u16 16),(R (R Z5752 u62 62) u126 126),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2558 113),Z6594,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3716,Z244,Z244⟩,⟨Z1119,(R (R Z5188 u62 62) u126 126),Z1119,Z1119⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z6044 u16 16) u80 80),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R Z2784 u126 126),Z6880,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z386,Z4750,Z386,Z386⟩,⟨Z1327,Z5448,Z1327,Z1327⟩,⟨(R u108 Z2178 108),(R (R Z6236 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2987 124),(R Z7270 u40 40),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z546,(R (R Z4903 u62 62) u126 126),Z546,Z546⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5597,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2357 109),Z6416,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3273,(R (R (R Z7453 u16 16) u40 40) u80 80),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,(R Z7773 u40 40),(R u1 Z91 1)⟩,⟨Z929,Z5093,Z929,Z929⟩,⟨(R Z1736 u33 33),(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2605 113),Z6676,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z282,Z3773,Z282,Z282⟩,⟨Z1160,Z5234,Z1160,Z1160⟩,⟨Z1965,Z6084,Z1965,Z1965⟩,⟨(R Z2834 u103 103),(R Z6971 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z455,Z4799,Z455,Z455⟩,⟨Z1358,(R (R Z5481 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2235,Z6284,Z2235,Z2235⟩,⟨(R u124 Z3030 124),(R (R Z7335 u40 40) u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z567,(R (R Z4929 u39 39) u103 103),Z567,Z567⟩,⟨(R u93 Z1493 93),Z5637,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),(R Z6458 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3323,(R (R Z7477 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,Z7845,(R u65 Z129 65)⟩,⟨(R u84 Z1017 84),Z5120,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5864 u62 62) u126 126),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2660,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z298,Z3829,Z298,Z298⟩,⟨Z1200,Z5264,Z1200,Z1200⟩,⟨Z2074,Z6128,Z2074,Z2074⟩,⟨(R Z2864 u40 40),(R (R Z7078 u16 16) u80 80),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z495,(R (R Z4824 u62 62) u126 126),Z495,Z495⟩,⟨Z1407,Z5521,Z1407,Z1407⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z618,Z4980,Z618,Z618⟩,⟨(R u93 Z1528 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R Z6502 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3372,(R Z7634 u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R Z7678 u88 88),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),(R (R Z5021 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1583 93),(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2530 49),Z6564,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3645,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1076 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,(R Z5998 u40 40),Z1856,Z1856⟩,⟨(R Z2756 u62 62),Z6843,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z351 u103 103),Z3886,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1286 93),Z5427,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2153,Z6194,Z2153,Z2153⟩,⟨(R u113 Z2934 113),Z7218,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z518,(R (R Z4866 u62 62) u126 126),Z518,Z518⟩,⟨(R u84 Z1447 84),(R (R Z5562 u39 39) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2324 109),Z6378,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3234,(R (R Z7438 u16 16) u80 80),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R Z7743 u40 40),(R u65 Z63 65)⟩,⟨(R (R Z906 u17 17) u20 20),Z5060,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1654 u88 88),(R (R Z5788 u62 62) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2577 49),(R Z6612 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z261,Z3733,Z261,Z261⟩,⟨(R Z1142 u88 88),Z5211,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,(R Z6054 u88 88),Z1924,Z1924⟩,⟨Z2789,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2789,Z2789⟩⟩,⟨⟨(R Z402 u88 88),Z4755,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1341,(R (R Z5456 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2205,(R Z6246 u88 88),Z2205,Z2205⟩,⟨Z2999,(R (R Z7296 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z554,Z4910,Z554,Z554⟩,⟨(R u29 Z1472 29),Z5602,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2364 109),Z6428,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3296 124),(R (R Z7458 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,Z7786,(R u1 Z101 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5100 u62 62) u126 126),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1759 u97 97),(R (R Z5827 u39 39) u103 103),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2615 113),Z6696,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z286,Z3795,Z286,Z286⟩,⟨Z1170,Z5243,Z1170,Z1170⟩,⟨Z1969,Z6092,Z1969,Z1969⟩,⟨(R Z2839 u103 103),(R Z6984 u40 40),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z466,Z4804,Z466,Z466⟩,⟨Z1368,(R (R Z5487 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z6298 u16 16) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3034 124),(R Z7345 u40 40),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4936,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1497 93),Z5649,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R Z6470 u88 88),Z2435,Z2435⟩,⟨Z3333,(R (R Z7484 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z146,Z3602,Z146,Z146⟩,⟨(R u84 Z1024 84),Z5126,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1821,Z5954,Z1821,Z1821⟩,⟨Z2666,(R (R (R Z6785 u16 16) u40 40) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z305,Z3849,Z305,Z305⟩,⟨Z1209,Z5278,Z1209,Z1209⟩,⟨(R Z2078 u103 103),Z6136,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2872,(R Z7151 u40 40),Z2872,Z2872⟩⟩,⟨⟨Z499,Z4829,Z499,Z499⟩,⟨Z1411,Z5526,Z1411,Z1411⟩,⟨(R u45 Z2298 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3091 124),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4986,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z5686 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2499 49),Z6518,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3382,(R (R Z7644 u40 40) u88 88),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3460,(R Z7689 u40 40),(R u1 Z36 1)⟩,⟨Z768,(R (R Z5030 u39 39) u103 103),Z768,Z768⟩,⟨(R u93 Z1593 93),(R (R Z5736 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),(R Z6572 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3665,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1091 u81 81),Z5172,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1860,Z6026,Z1860,Z1860⟩,⟨Z2770,(R Z6857 u40 40),Z2770,Z2770⟩⟩,⟨⟨Z356,Z4738,Z356,Z356⟩,⟨(R u93 Z1299 93),Z5434,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2159 u44 44),(R Z6202 u40 40),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2956,(R Z7249 u40 40),Z2956,Z2956⟩⟩,⟨⟨Z525,(R (R Z4877 u39 39) u103 103),Z525,Z525⟩,⟨Z1451,(R (R Z5570 u62 62) u126 126),Z1451,Z1451⟩,⟨Z2329,Z6390,Z2329,Z2329⟩,⟨Z3245,(R (R Z7444 u16 16) u80 80),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R Z7747 u40 40),(R u65 Z67 65)⟩,⟨(R u84 Z921 84),Z5066,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5795 u39 39) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R Z6620 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z265,Z3759,Z265,Z265⟩,⟨Z1146,(R (R Z5220 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1951,Z6062,Z1951,Z1951⟩,⟨(R Z2810 u39 39),(R (R (R Z6938 u16 16) u40 40) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z406,Z4761,Z406,Z406⟩,⟨Z1348,(R (R Z5462 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u108 Z2218 108),Z6256,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3020 u60 60),(R (R Z7301 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z558,Z4915,Z558,Z558⟩,⟨(R u93 Z1485 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z6440,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3308 124),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R Z7804 u40 40),(R u65 Z115 65)⟩,⟨(R u84 Z968 84),Z5111,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1763 u97 97),(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2628,(R (R Z6716 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z290,Z3811,Z290,Z290⟩,⟨Z1186,Z5249,Z1186,Z1186⟩,⟨Z1974,Z6108,Z1974,Z1974⟩,⟨Z2844,Z7027,Z2844,Z2844⟩⟩,⟨⟨Z476,Z4812,Z476,Z476⟩,⟨Z1380,(R (R Z5497 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3042,(R Z7372 u40 40),Z3042,Z3042⟩⟩,⟨⟨Z593,(R (R Z4958 u39 39) u103 103),Z593,Z593⟩,⟨(R u29 Z1501 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2459 u16 16) u40 40),(R Z6480 u88 88),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3351,(R (R Z7488 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3616,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1031 84),Z5137,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1842 u44 44),Z5966,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z6790 u16 16) u80 80),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R Z323 u39 39),Z3855,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1216,(R (R Z5286 u39 39) u103 103),Z1216,Z1216⟩,⟨Z2082,Z6154,Z2082,Z2082⟩,⟨Z2883,Z7183,Z2883,Z2883⟩⟩,⟨⟨Z504,(R (R Z4836 u62 62) u126 126),Z504,Z504⟩,⟨Z1416,Z5535,Z1416,Z1416⟩,⟨(R u45 Z2312 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3096 124),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4993,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5696 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6528,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3397,(R Z7651 u88 88),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,(R (R Z7662 u40 40) u88 88),(R u1 Z4 1)⟩,⟨Z714,Z5005,Z714,Z714⟩,⟨(R u29 Z1566 29),(R (R Z5715 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,(R Z6540 u40 40),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z173 84),Z3632,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1039 84),Z5147,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u108 Z1849 108),Z5978,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2713 113),(R (R Z6821 u40 40) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨(R Z1227 u20 20),Z5297,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2116 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2892 u88 88),(R (R Z7193 u16 16) u80 80),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z509,Z4848,Z509,Z509⟩,⟨Z1440,(R (R Z5543 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6350,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R Z7706 u40 40),(R u1 Z41 1)⟩,⟨Z776,(R (R Z5045 u62 62) u126 126),Z776,Z776⟩,⟨(R Z1627 u16 16),(R (R Z5745 u62 62) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2555 113),Z6588,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,Z5179,Z1111,Z1111⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R Z2781 u126 126),Z6873,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4744,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1322,Z5442,Z1322,Z1322⟩,⟨(R u108 Z2175 108),Z6222,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z2975 124),(R Z7266 u40 40),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z543,Z4888,Z543,Z543⟩,⟨(R u84 Z1456 84),Z5591,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2336 45),Z6410,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3263,(R (R Z7450 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R Z7770 u40 40),Z88⟩,⟨Z926,Z5089,Z926,Z926⟩,⟨Z1730,(R (R Z5816 u62 62) u126 126),Z1730,Z1730⟩,⟨(R u113 Z2602 113),Z6662,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z3764,Z276,Z276⟩,⟨Z1154,Z5228,Z1154,Z1154⟩,⟨Z1961,(R Z6072 u40 40),Z1961,Z1961⟩,⟨Z2822,(R (R Z6945 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z441 65),Z4775,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z5474,Z1355,Z1355⟩,⟨(R u108 Z2224 108),Z6272,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3026 124),(R (R Z7306 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z563,Z4924,Z563,Z563⟩,⟨(R u93 Z1490 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R Z6452 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,(R (R Z7474 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,Z7833,(R u65 Z126 65)⟩,⟨Z979,Z5117,Z979,Z979⟩,⟨Z1799,(R (R Z5852 u62 62) u126 126),Z1799,Z1799⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z6764 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z295,Z3824,Z295,Z295⟩,⟨(R Z1197 u88 88),(R (R Z5260 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2070,Z6120,Z2070,Z2070⟩,⟨Z2853,(R (R Z7073 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z489,(R (R Z4818 u39 39) u103 103),Z489,Z489⟩,⟨Z1394,Z5514,Z1394,Z1394⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z6312 u16 16) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3082 124),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4971 u39 39) u103 103),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1508 29),(R (R Z5670 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2472 108),Z6496,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3359,(R Z7576 u88 88),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R Z7674 u88 88),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),Z5011,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5725 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z6556,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3641,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u29 Z1044 29),Z5158,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1853 108),Z5992,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2731,(R Z6831 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R Z348 u103 103),Z3882,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1267 29),(R (R Z5312 u62 62) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2133 u97 97),Z6184,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2927 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z513,(R (R Z4857 u62 62) u126 126),Z513,Z513⟩,⟨(R u84 Z1444 84),(R (R Z5557 u62 62) u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2321 109),Z6362,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,(R (R Z7434 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R Z7733 u40 40),(R u1 Z45 1)⟩,⟨Z903,(R (R Z5056 u62 62) u126 126),Z903,Z903⟩,⟨(R Z1631 u16 16),(R (R Z5764 u39 39) u103 103),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2574,Z6598,Z2574,Z2574⟩⟩,⟨⟨Z247,Z3719,Z247,Z247⟩,⟨Z1128,Z5189,Z1128,Z1128⟩,⟨(R u109 Z1905 109),Z6046,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2785 u126 126),(R (R Z6886 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z392,Z4751,Z392,Z392⟩,⟨Z1328,(R (R Z5452 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2182,Z6238,Z2182,Z2182⟩,⟨(R u124 Z2988 124),Z7286,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z548,Z4904,Z548,Z548⟩,⟨(R u29 Z1468 29),Z5599,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),(R Z6418 u40 40),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3274,(R (R Z7455 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R Z7774 u40 40),(R u1 Z92 1)⟩,⟨(R Z934 u81 81),(R (R Z5094 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1737 u33 33),(R (R Z5822 u39 39) u103 103),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2612 113),Z6680,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z3774,Z283,Z283⟩,⟨Z1164,Z5236,Z1164,Z1164⟩,⟨Z1966,Z6086,Z1966,Z1966⟩,⟨(R Z2836 u103 103),(R (R Z6974 u40 40) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z459,Z4800,Z459,Z459⟩,⟨Z1359,(R (R Z5482 u39 39) u103 103),Z1359,Z1359⟩,⟨Z2241,Z6288,Z2241,Z2241⟩,⟨(R u124 Z3031 124),(R Z7337 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z568,Z4931,Z568,Z568⟩,⟨(R u93 Z1494 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),(R Z6460 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3325,(R (R Z7478 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1018 84),Z5121,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1815 u97 97),(R (R Z5868 u62 62) u126 126),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6782 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z299,Z3830,Z299,Z299⟩,⟨Z1203,(R (R Z5266 u62 62) u126 126),Z1203,Z1203⟩,⟨Z2075,Z6130,Z2075,Z2075⟩,⟨Z2867,(R (R Z7080 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z496,Z4825,Z496,Z496⟩,⟨Z1408,Z5522,Z1408,Z1408⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7406 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4981,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2492 49),(R Z6504 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3373,(R Z7638 u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,(R Z7681 u88 88),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z5023,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5731 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),Z6566,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3649,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u93 Z1077 93),(R (R Z5168 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,Z6008,Z1857,Z1857⟩,⟨Z2757,Z6847,Z2757,Z2757⟩⟩,⟨⟨(R Z352 u103 103),Z4733,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z6196,Z2156,Z2156⟩,⟨(R u113 Z2939 113),(R Z7229 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z519,Z4867,Z519,Z519⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2325 109),Z6382,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3235,(R (R Z7439 u16 16) u80 80),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R Z7744 u40 40),(R u65 Z64 65)⟩,⟨(R (R Z907 u17 17) u20 20),Z5061,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z5789 u39 39) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),(R Z6614 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z262,Z3735,Z262,Z262⟩,⟨(R Z1143 u88 88),(R (R Z5214 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1931,(R Z6056 u88 88),Z1931,Z1931⟩,⟨Z2796,(R (R Z6935 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4756,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1342,Z5457,Z1342,Z1342⟩,⟨Z2209,(R Z6248 u88 88),Z2209,Z2209⟩,⟨Z3011,(R (R Z7297 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z555,Z4911,Z555,Z555⟩,⟨(R u29 Z1474 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2381 u126 126),Z6432,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨(R u124 Z3297 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3547,Z7787,(R u1 Z102 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z5101,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1760 u97 97),(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2616 113),Z6698,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z287,Z3797,Z287,Z287⟩,⟨Z1171,(R (R Z5245 u62 62) u126 126),Z1171,Z1171⟩,⟨Z1971,Z6094,Z1971,Z1971⟩,⟨Z2840,Z6987,Z2840,Z2840⟩⟩,⟨⟨Z471,(R (R Z4805 u39 39) u103 103),Z471,Z471⟩,⟨Z1369,Z5488,Z1369,Z1369⟩,⟨(R u108 Z2272 108),(R (R Z6300 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 Z3035 124),(R Z7354 u40 40),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4953,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1498 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6472 u88 88),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3335,(R (R Z7485 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z159,Z3613,Z159,Z159⟩,⟨(R u84 Z1025 84),(R (R Z5130 u39 39) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1822,Z5958,Z1822,Z1822⟩,⟨(R u84 Z2667 84),(R (R Z6787 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z308,Z3850,Z308,Z308⟩,⟨Z1210,Z5279,Z1210,Z1210⟩,⟨(R Z2079 u103 103),(R Z6138 u40 40),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2874,Z7163,Z2874,Z2874⟩⟩,⟨⟨Z501,(R (R Z4830 u39 39) u103 103),Z501,Z501⟩,⟨Z1412,(R (R Z5530 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u45 Z2300 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4989 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1552 u126 126),Z5687,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6520,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3385,(R Z7646 u88 88),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3462,Z7695,(R u1 Z37 1)⟩,⟨(R Z771 u80 80),(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1594 93),Z5737,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),Z6578,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3668,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1095,Z5173,Z1095,Z1095⟩,⟨(R u108 Z1861 108),Z6030,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2772,(R Z6859 u40 40),Z2772,Z2772⟩⟩,⟨⟨Z359,Z4739,Z359,Z359⟩,⟨(R Z1304 u81 81),(R (R Z5435 u39 39) u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u108 Z2164 108),(R Z6204 u40 40),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7255,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z531,(R (R Z4879 u39 39) u103 103),Z531,Z531⟩,⟨(R u124 Z1452 124),(R (R Z5575 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2330 45),Z6392,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,(R (R (R Z7445 u16 16) u40 40) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,Z7754,(R u65 Z68 65)⟩,⟨(R u84 Z922 84),Z5069,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1712,(R (R Z5800 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R Z6622 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z3760,Z267,Z267⟩,⟨(R Z1147 u88 88),Z5221,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1953,Z6064,Z1953,Z1953⟩,⟨Z2815,(R (R Z6940 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z408 1),Z4764,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,Z5463,Z1350,Z1350⟩,⟨(R u108 Z2219 108),Z6258,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3021 u60 60),(R (R Z7302 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z559,Z4916,Z559,Z559⟩,⟨(R u93 Z1486 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z6442,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3309 124),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R Z7805 u40 40),(R u65 Z116 65)⟩,⟨(R u84 Z969 84),(R (R Z5113 u62 62) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1765,(R (R Z5841 u62 62) u126 126),Z1765,Z1765⟩,⟨(R Z2649 u60 60),Z6720,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z291,Z3813,Z291,Z291⟩,⟨Z1190,(R (R Z5250 u39 39) u103 103),Z1190,Z1190⟩,⟨Z1975,(R (R Z6110 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2845,(R (R Z7038 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z477,Z4814,Z477,Z477⟩,⟨Z1381,(R (R Z5504 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3044,(R Z7374 u40 40),Z3044,Z3044⟩⟩,⟨⟨Z594,Z4959,Z594,Z594⟩,⟨(R u29 Z1502 29),Z5656,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R Z6484 u88 88),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3352,(R Z7501 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3617,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1035 84),(R (R Z5140 u39 39) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1845,Z5968,Z1845,Z1845⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z328,Z3856,Z328,Z328⟩,⟨Z1217,(R (R Z5288 u39 39) u103 103),Z1217,Z1217⟩,⟨Z2083,Z6156,Z2083,Z2083⟩,⟨(R Z2888 u88 88),(R (R Z7189 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z505,Z4837,Z505,Z505⟩,⟨Z1419,Z5536,Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4996,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1556 29),Z5697,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),Z6530,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3399,(R (R Z7652 u40 40) u88 88),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3430,(R (R Z7663 u40 40) u88 88),(R u1 Z8 1)⟩,⟨(R Z718 u80 80),Z5006,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5717 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z6546,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3633,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5149 u39 39) u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1850,(R Z5982 u88 88),Z1850,Z1850⟩,⟨(R u113 Z2719 113),(R Z6823 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,Z3875,Z340,Z340⟩,⟨Z1254,(R (R Z5301 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z6178,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,(R (R (R Z7194 u16 16) u40 40) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z510,Z4849,Z510,Z510⟩,⟨(R u84 Z1441 84),Z5547,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2318 109),(R Z6354 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R Z7709 u40 40),(R u1 Z42 1)⟩,⟨Z883,Z5046,Z883,Z883⟩,⟨Z1628,(R (R Z5748 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u113 Z2556 113),Z6590,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R (R Z5181 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u45 Z1879 45),Z6040,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2782 u126 126),Z6874,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z380,Z4747,Z380,Z380⟩,⟨Z1323,(R (R Z5446 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u108 Z2176 108),Z6228,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z2976 124),(R Z7267 u40 40),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z544,(R (R Z4899 u62 62) u126 126),Z544,Z544⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5592,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2338 45),Z6412,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3264,(R (R Z7451 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3534,(R Z7771 u40 40),(R u1 Z89 1)⟩,⟨Z927,Z5090,Z927,Z927⟩,⟨Z1731,(R (R Z5817 u39 39) u103 103),Z1731,Z1731⟩,⟨(R u113 Z2603 113),Z6666,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z277,Z3765,Z277,Z277⟩,⟨Z1155,Z5229,Z1155,Z1155⟩,⟨Z1962,Z6078,Z1962,Z1962⟩,⟨Z2828,Z6948,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4782 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z5477,Z1356,Z1356⟩,⟨(R u108 Z2225 108),Z6278,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3028 124),(R Z7320 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z564,Z4925,Z564,Z564⟩,⟨(R u93 Z1491 93),Z5632,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),(R Z6454 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,(R (R Z7475 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,Z7836,(R u65 Z127 65)⟩,⟨Z980,Z5118,Z980,Z980⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5858 u62 62) u126 126),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6771 u40 40),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z296,Z3825,Z296,Z296⟩,⟨(R Z1198 u88 88),Z5261,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2071,(R Z6122 u88 88),Z2071,Z2071⟩,⟨Z2855,(R (R (R Z7074 u16 16) u40 40) u80 80),Z2855,Z2855⟩⟩,⟨⟨Z491,Z4819,Z491,Z491⟩,⟨Z1402,(R (R Z5519 u62 62) u126 126),Z1402,Z1402⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6314 u16 16) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z7400 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4977 u62 62) u126 126),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1526 u62 62),Z5674,(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R u108 Z2478 108),Z6498,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3361,(R Z7607 u40 40),Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R Z7676 u88 88),(R u65 Z21 65)⟩,⟨Z722,Z5014,Z722,Z722⟩,⟨(R u93 Z1581 93),(R (R Z5726 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),Z6558,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3642,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1065 u17 17),(R (R Z5163 u62 62) u126 126),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1854,Z5994,Z1854,Z1854⟩,⟨Z2734,Z6838,Z2734,Z2734⟩⟩,⟨⟨(R Z349 u103 103),Z3883,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1278 u17 17),Z5422,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2136,(R Z6186 u88 88),Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z515,Z4858,Z515,Z515⟩,⟨Z1445,(R (R Z5559 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u109 Z2322 109),Z6366,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3216,(R (R Z7435 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z61,Z3496,Z7740,Z61⟩,⟨(R (R Z904 u17 17) u20 20),Z5058,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1632 u16 16),(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2575,Z6600,Z2575,Z2575⟩⟩,⟨⟨Z255,Z3722,Z255,Z255⟩,⟨Z1139,(R (R Z5192 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u109 Z1906 109),Z6048,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u126 126),(R Z6909 u40 40),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4753,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,Z5453,Z1330,Z1330⟩,⟨Z2187,Z6242,Z2187,Z2187⟩,⟨Z2992,(R (R Z7293 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z550,Z4906,Z550,Z550⟩,⟨(R u29 Z1469 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2360 109),(R Z6420 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3284,(R (R Z7456 u16 16) u80 80),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3542,(R Z7775 u40 40),(R u1 Z99 1)⟩,⟨Z936,Z5096,Z936,Z936⟩,⟨Z1755,(R (R Z5824 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2613 113),Z6692,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z284,Z3793,Z284,Z284⟩,⟨Z1165,Z5238,Z1165,Z1165⟩,⟨Z1967,Z6088,Z1967,Z1967⟩,⟨(R Z2837 u103 103),(R Z6981 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z460,Z4802,Z460,Z460⟩,⟨Z1360,(R (R Z5484 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u108 Z2269 108),(R (R Z6294 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3032 124),(R Z7339 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z573,Z4933,Z573,Z573⟩,⟨(R u93 Z1495 93),Z5642,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),(R (R Z6462 u40 40) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3328,(R (R Z7481 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z139,Z3594,Z139,Z139⟩,⟨(R u84 Z1019 84),Z5123,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5871 u62 62) u126 126),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u84 Z2664 84),(R (R Z6783 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z300,Z3843,Z300,Z300⟩,⟨Z1204,(R (R Z5275 u62 62) u126 126),Z1204,Z1204⟩,⟨Z2076,Z6132,Z2076,Z2076⟩,⟨Z2868,(R (R Z7081 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z497,Z4826,Z497,Z497⟩,⟨Z1409,(R (R Z5524 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u108 Z2290 108),(R (R Z6326 u16 16) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z3089 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4983 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),Z6512,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3375,(R Z7641 u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3456,(R Z7684 u88 88),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z750,(R (R Z5027 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1591 93),Z5732,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),Z6568,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3651,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1082 93),(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1858 108),Z6014,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2763,(R Z6848 u40 40),Z2763,Z2763⟩⟩,⟨⟨Z353,Z4734,Z353,Z353⟩,⟨(R u93 Z1292 93),Z5431,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2157 u44 44),Z6198,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2942,(R Z7240 u40 40),Z2942,Z2942⟩⟩,⟨⟨Z522,(R (R Z4874 u62 62) u126 126),Z522,Z522⟩,⟨(R u124 Z1449 124),(R (R Z5565 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2326 109),Z6384,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,(R (R Z7442 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,(R Z7745 u40 40),(R u65 Z65 65)⟩,⟨(R Z908 u17 17),Z5062,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5792 u39 39) u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R Z6616 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z3756,Z263,Z263⟩,⟨(R Z1144 u88 88),Z5215,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,Z6058,Z1943,Z1943⟩,⟨Z2802,(R (R Z6936 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4757,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1344,Z5458,Z1344,Z1344⟩,⟨(R Z2212 u44 44),Z6252,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3016,(R (R Z7298 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z556,Z4912,Z556,Z556⟩,⟨(R u29 Z1483 29),Z5610,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,Z6434,Z2382,Z2382⟩,⟨Z3299,(R (R Z7460 u16 16) u80 80),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3550,Z7793,(R u1 Z103 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z5104,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1761 u97 97),(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2617 113),Z6700,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z288,Z3799,Z288,Z288⟩,⟨Z1172,Z5246,Z1172,Z1172⟩,⟨Z1972,Z6102,Z1972,Z1972⟩,⟨Z2841,Z6991,Z2841,Z2841⟩⟩,⟨⟨Z472,Z4809,Z472,Z472⟩,⟨Z1370,(R (R Z5492 u62 62) u126 126),Z1370,Z1370⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3037,(R Z7362 u40 40),Z3037,Z3037⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4955,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1499 93),Z5653,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6476 u88 88),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3337,(R (R Z7486 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3614,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1029 84),Z5132,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1828,Z5962,Z1828,Z1828⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6788 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z314,Z3852,Z314,Z314⟩,⟨Z1211,(R (R Z5283 u62 62) u126 126),Z1211,Z1211⟩,⟨(R Z2080 u103 103),(R Z6140 u40 40),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2878,(R (R Z7173 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z502,Z4831,Z502,Z502⟩,⟨Z1413,Z5531,Z1413,Z1413⟩,⟨(R u45 Z2301 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7419 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4990,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z5689,Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z6522,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3390,(R Z7647 u88 88),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3463,Z7696,(R u1 Z38 1)⟩,⟨(R Z772 u80 80),(R (R Z5035 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1595 93),Z5739,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2552 113),Z6580,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z218,Z3670,Z218,Z218⟩,⟨Z1098,Z5174,Z1098,Z1098⟩,⟨(R u108 Z1862 108),Z6032,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2773,(R Z6861 u40 40),Z2773,Z2773⟩⟩,⟨⟨Z365,Z4741,Z365,Z365⟩,⟨Z1307,Z5436,Z1307,Z1307⟩,⟨(R u108 Z2165 108),Z6210,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7257 u40 40),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z536,(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),Z536,Z536⟩,⟨(R u84 Z1453 84),(R (R Z5582 u62 62) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2331 45),(R Z6402 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3259,(R (R Z7447 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,Z7758,(R u65 Z69 65)⟩,⟨(R u84 Z923 84),(R (R Z5071 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1723,Z5801,Z1723,Z1723⟩,⟨(R u49 Z2589 49),(R Z6624 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z268,Z3761,Z268,Z268⟩,⟨Z1148,Z5222,Z1148,Z1148⟩,⟨Z1954,Z6066,Z1954,Z1954⟩,⟨Z2817,(R (R Z6941 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z429,(R (R Z4766 u62 62) u126 126),Z429,Z429⟩,⟨Z1351,Z5464,Z1351,Z1351⟩,⟨(R u108 Z2220 108),Z6260,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3022 u60 60),(R (R Z7303 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z560,(R (R Z4919 u62 62) u126 126),Z560,Z560⟩,⟨(R u93 Z1487 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z6444,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3314 u126 126),(R (R (R Z7465 u16 16) u40 40) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,(R Z7807 u40 40),(R u65 Z117 65)⟩,⟨(R u84 Z970 84),Z5114,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5842,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6733 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z292,Z3816,Z292,Z292⟩,⟨Z1193,Z5251,Z1193,Z1193⟩,⟨Z1976,(R (R Z6112 u16 16) u80 80),Z1976,Z1976⟩,⟨Z2847,(R (R Z7069 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z478,Z4815,Z478,Z478⟩,⟨Z1383,Z5505,Z1383,Z1383⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z6306 u16 16) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3051,(R Z7375 u40 40),Z3051,Z3051⟩⟩,⟨⟨(R u108 Z595 108),Z4962,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1503 29),(R (R Z5661 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R Z6488 u88 88),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3353,Z7517,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3618,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5141,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u108 Z1846 108),(R (R Z5970 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2682 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,Z3857,Z329,Z329⟩,⟨Z1221,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),Z1221,Z1221⟩,⟨(R u45 Z2084 45),Z6170,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2889 u88 88),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z506,Z4839,Z506,Z506⟩,⟨Z1425,Z5538,Z1425,Z1425⟩,⟨(R u109 Z2314 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5000 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5703 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z6534,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3401,(R Z7656 u88 88),Z3401,Z3401⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3432,(R (R Z7666 u40 40) u88 88),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z719 u80 80),Z5008,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1568 29),Z5718,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z6552,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3635,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5150,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1851,Z5986,Z1851,Z1851⟩,⟨(R u113 Z2720 113),(R Z6825 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,⟨(R u29 Z1255 29),Z5302,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6180,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z511,(R (R Z4851 u39 39) u103 103),Z511,Z511⟩,⟨Z1442,(R (R Z5549 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u109 Z2319 109),(R Z6356 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R Z7710 u40 40),(R u1 Z43 1)⟩,⟨Z900,(R (R Z5052 u62 62) u126 126),Z900,Z900⟩,⟨(R Z1629 u16 16),Z5749,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2557 113),Z6592,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3712,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1117,Z5182,Z1117,Z1117⟩,⟨(R u45 Z1880 45),(R (R Z6042 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2783,Z6877,Z2783,Z2783⟩⟩,⟨⟨Z383,(R (R Z4749 u62 62) u126 126),Z383,Z383⟩,⟨Z1326,Z5447,Z1326,Z1326⟩,⟨(R u108 Z2177 108),(R (R Z6234 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z2986 124),(R Z7269 u40 40),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z545,Z4900,Z545,Z545⟩,⟨(R u124 Z1458 124),(R (R Z5596 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2356 109),Z6414,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3272,(R (R Z7452 u16 16) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R Z7772 u40 40),(R u1 Z90 1)⟩,⟨Z928,Z5091,Z928,Z928⟩,⟨(R Z1735 u33 33),(R (R Z5819 u39 39) u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2604 113),Z6668,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z3767,Z281,Z281⟩,⟨Z1158,(R (R Z5233 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1963,Z6082,Z1963,Z1963⟩,⟨Z2831,(R Z6951 u40 40),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),Z4783,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,(R (R Z5479 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2231,Z6280,Z2231,Z2231⟩,⟨(R u124 Z3029 124),(R Z7332 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z565,Z4926,Z565,Z565⟩,⟨(R u93 Z1492 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R Z6456 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3321,(R (R Z7476 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,Z7839,(R u65 Z128 65)⟩,⟨(R Z988 u81 81),(R (R Z5119 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5862 u62 62) u126 126),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u124 Z2659 124),(R (R Z6779 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z297,Z3826,Z297,Z297⟩,⟨(R Z1199 u88 88),Z5262,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2072,Z6126,Z2072,Z2072⟩,⟨Z2858,(R (R Z7076 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z492,Z4822,Z492,Z492⟩,⟨Z1406,Z5520,Z1406,Z1406⟩,⟨(R u108 Z2286 108),(R (R Z6316 u16 16) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u124 Z3085 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4979,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2485 u80 80),Z6500,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3368,Z7623,Z3368,Z3368⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R Z7677 u88 88),(R u65 Z24 65)⟩,⟨Z724,(R (R Z5019 u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1582 93),(R (R Z5728 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),Z6560,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3644,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1070 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1855 108),Z5996,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2750,(R Z6840 u40 40),Z2750,Z2750⟩⟩,⟨⟨(R Z350 u103 103),Z3885,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1281 93),Z5424,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2144,Z6192,Z2144,Z2144⟩,⟨(R u113 Z2933 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z517,(R (R Z4860 u39 39) u103 103),Z517,Z517⟩,⟨(R u124 Z1446 124),(R (R Z5560 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2323 109),Z6368,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3232,(R (R (R Z7436 u16 16) u40 40) u80 80),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R Z7742 u40 40),(R u65 Z62 65)⟩,⟨(R (R Z905 u17 17) u20 20),Z5059,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5767 u39 39) u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R Z6606 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z256,Z3724,Z256,Z256⟩,⟨Z1140,Z5209,Z1140,Z1140⟩,⟨(R (R Z1920 u97 97) u103 103),Z6050,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2787,(R (R Z6932 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z401 u80 80),Z4754,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1335,Z5454,Z1335,Z1335⟩,⟨Z2189,Z6244,Z2189,Z2189⟩,⟨(R Z2997 u126 126),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z551,Z4909,Z551,Z551⟩,⟨(R u29 Z1470 29),Z5601,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2362 109),Z6426,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3295 124),(R (R Z7457 u16 16) u80 80),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3545,Z7782,(R u1 Z100 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z5098,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1756,(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z6694,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,Z3794,Z285,Z285⟩,⟨Z1167,(R (R Z5239 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1968,Z6090,Z1968,Z1968⟩,⟨(R Z2838 u103 103),Z6983,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z465,Z4803,Z465,Z465⟩,⟨Z1362,(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),Z1362,Z1362⟩,⟨(R u108 Z2270 108),(R (R Z6296 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3033 124),(R Z7341 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z579,(R (R Z4935 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1496 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2433 u103 103),(R (R Z6464 u40 40) u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3330,(R (R Z7482 u16 16) u80 80),Z3330,Z3330⟩⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨(R u84 Z1023 84),(R (R Z5125 u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1818,Z5915,Z1818,Z1818⟩,⟨(R u124 Z2665 124),(R (R Z6784 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z302,Z3847,Z302,Z302⟩,⟨Z1205,(R (R Z5277 u39 39) u103 103),Z1205,Z1205⟩,⟨(R Z2077 u103 103),Z6134,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2869,(R (R Z7110 u40 40) u88 88),Z2869,Z2869⟩⟩,⟨⟨Z498,Z4827,Z498,Z498⟩,⟨Z1410,Z5525,Z1410,Z1410⟩,⟨(R u45 Z2297 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7410 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4985,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1532 93),(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2496 49),Z6516,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3378,(R Z7643 u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3458,Z7688,Z35⟩,⟨Z767,Z5028,Z767,Z767⟩,⟨(R u93 Z1592 93),Z5734,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),(R Z6570 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z189,Z3656,Z189,Z189⟩,⟨(R u93 Z1083 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1859 108),Z6018,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2764,Z6855,Z2764,Z2764⟩⟩,⟨⟨Z354,Z4736,Z354,Z354⟩,⟨(R u93 Z1293 93),Z5432,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2158 u44 44),Z6200,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2946,Z7248,Z2946,Z2946⟩⟩,⟨⟨Z524,(R (R Z4876 u39 39) u103 103),Z524,Z524⟩,⟨(R u84 Z1450 84),Z5566,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2328 109),Z6386,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3242,(R (R Z7443 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R Z7746 u40 40),(R u65 Z66 65)⟩,⟨(R u84 Z920 84),(R (R Z5065 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),(R Z6618 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z264,Z3758,Z264,Z264⟩,⟨(R Z1145 u88 88),Z5218,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1948 u40 40),Z6060,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2805,(R (R Z6937 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4760 u39 39) u103 103),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1347,Z5460,Z1347,Z1347⟩,⟨(R u108 Z2217 108),Z6254,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,(R (R (R Z7299 u16 16) u40 40) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z557,(R (R Z4913 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1484 93),Z5618,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6436,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3307 124),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3559,(R Z7803 u40 40),(R u1 Z104 1)⟩,⟨(R u84 Z967 84),Z5105,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1762 u97 97),(R (R Z5834 u39 39) u103 103),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2626,Z6704,Z2626,Z2626⟩⟩,⟨⟨Z289,Z3800,Z289,Z289⟩,⟨Z1173,Z5247,Z1173,Z1173⟩,⟨Z1973,Z6106,Z1973,Z1973⟩,⟨Z2842,(R Z7011 u40 40),Z2842,Z2842⟩⟩,⟨⟨Z475,(R (R Z4811 u62 62) u126 126),Z475,Z475⟩,⟨Z1376,Z5493,Z1376,Z1376⟩,⟨(R u108 Z2275 108),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3038,(R Z7371 u40 40),Z3038,Z3038⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4957,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1500,Z5654,Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6478 u88 88),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3339,(R (R Z7487 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z163,Z3615,Z163,Z163⟩,⟨(R u84 Z1030 84),(R (R Z5136 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1834,Z5964,Z1834,Z1834⟩,⟨(R u124 Z2671 124),(R (R Z6789 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z321,Z3854,Z321,Z321⟩,⟨Z1215,(R (R Z5285 u39 39) u103 103),Z1215,Z1215⟩,⟨(R Z2081 u103 103),Z6146,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2880,(R Z7180 u40 40),Z2880,Z2880⟩⟩,⟨⟨Z503,Z4834,Z503,Z503⟩,⟨Z1414,(R (R Z5534 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2303 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7421 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4991,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5691 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6524,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3395,(R Z7648 u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3465,(R Z7697 u40 40),(R u1 Z39 1)⟩,⟨(R Z773 u80 80),Z5037,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R (R Z5741 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z6584,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1107,(R (R Z5176 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1863,Z6034,Z1863,Z1863⟩,⟨Z2776,(R Z6862 u40 40),Z2776,Z2776⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4742,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1310,Z5439,Z1310,Z1310⟩,⟨(R u108 Z2166 108),Z6212,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2970 u60 60),Z7260,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z539,(R (R Z4882 u39 39) u103 103),Z539,Z539⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5586 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2333 45),(R Z6404 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3260,(R (R Z7448 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,Z7759,(R u65 Z70 65)⟩,⟨(R u84 Z924 84),Z5072,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1727,(R (R Z5805 u62 62) u126 126),Z1727,Z1727⟩,⟨(R u49 Z2590 49),Z6658,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z270,Z3762,Z270,Z270⟩,⟨Z1149,Z5223,Z1149,Z1149⟩,⟨Z1957,Z6068,Z1957,Z1957⟩,⟨Z2818,(R (R Z6942 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),Z4767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5469,Z1353,Z1353⟩,⟨(R u108 Z2222 108),(R Z6262 u40 40),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3023 u60 60),(R (R Z7304 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z561,Z4920,Z561,Z561⟩,⟨(R u93 Z1488 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6446,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3317,(R (R (R Z7466 u16 16) u40 40) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R Z7808 u40 40),(R u65 Z118 65)⟩,⟨(R u84 Z971 84),Z5115,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1789 u33 33),(R (R Z5848 u62 62) u126 126),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2651 u20 20),(R (R Z6749 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z293,Z3820,Z293,Z293⟩,⟨(R Z1195 u88 88),(R (R Z5256 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2068,Z6114,Z2068,Z2068⟩,⟨Z2849,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2849,Z2849⟩⟩,⟨⟨Z486,Z4816,Z486,Z486⟩,⟨Z1389,(R (R Z5508 u62 62) u126 126),Z1389,Z1389⟩,⟨(R u108 Z2281 108),(R (R Z6308 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3079 124),Z7384,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4964 u62 62) u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1505 29),Z5662,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2466 108),(R Z6492 u88 88),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3355,Z7557,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3619,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5142,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1847,(R (R Z5972 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u49 Z2693 49),(R Z6819 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z331,Z3861,Z331,Z331⟩,⟨(R Z1224 u20 20),(R (R Z5291 u39 39) u103 103),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 Z2110 109),Z6172,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2890 u88 88),(R (R Z7191 u16 16) u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z507,(R (R Z4841 u39 39) u103 103),Z507,Z507⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5540 u62 62) u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3100 124),(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z695 u16 16),Z5001,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5707 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6536,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3403,(R Z7659 u88 88),Z3403,Z3403⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35440 ok35440)
